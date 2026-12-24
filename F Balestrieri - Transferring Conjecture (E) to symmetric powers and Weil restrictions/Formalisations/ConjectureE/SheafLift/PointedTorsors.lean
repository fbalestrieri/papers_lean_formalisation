import ConjectureE.SheafLift.PrimeTorsors
import ConjectureE.Disc.IteratedBaseChange
import ConjectureE.Core.LocalRepresentatives
import ConjectureE.EtaleScheme.GaloisPoint

/-! # Prime cyclic torsors with a point -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

namespace Cyclic
variable {k : Type} [Field k] {X : Scheme.{0}} {T : X.Etale}
    {n : ℕ} {r : Label n → (T ⟶ T)} {i : T ⟶ Brauer.topTest X}

theorem finite_after (p : X ⟶ space k) (fin : FiniteOverExtensions p)
    (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F] :
    FiniteOverExtensions (extensionStructure F p) := by
  intro L _ _ _
  letI : Algebra k L := Algebra.compHom L (algebraMap k F)
  haveI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite k L := Module.Finite.trans F L
  let e := Disc.direct F L p
  haveI := fin L
  have he : e.hom ≫ extensionStructure L p = extensionStructure L (extensionStructure F p) :=
    Disc.direct_snd F L p
  rw [← he]
  apply finite_modulo_of_surjective
  · intro b
    exact ⟨brauerPullback e.inv b,by
      rw [← AddMonoidHom.comp_apply,← brauerPullback_comp,e.hom_inv_id]
      exact DFunLike.congr_fun (brauerPullback_id _) b⟩
  intro a
  exact ⟨a,by rw [brauerPullback_comp]; rfl⟩

variable [NumberField k]

theorem pointed_section (p : X ⟶ space k) [Smooth p] [QuasiCompact p] [IsIntegral X]
    (fin : FiniteOverExtensions p) (prime : Nat.Prime n) [IsFinite T.hom] (t : Torsor i r)
    (y : space k ⟶ T.left) (hy : y ≫ T.hom ≫ p = 𝟙 _) :
    ∃ a : X ⟶ T.left, a ≫ T.hom = 𝟙 _ := by
  haveI : NeZero n := ⟨prime.ne_zero⟩
  have card : Nat.card (Label n) = n := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)
  refine (t.integral_or_section (card.symm ▸ prime) p).resolve_left ?_
  intro h
  haveI := finite_extension_etale ℚ k
  let C : EtaleScheme.Cover X := { X := T.left, p := T.hom, finite := inferInstance, etale := T.prop }
  obtain ⟨E,hE,nE,F,gal,j,x,e,hj,he⟩ := EtaleScheme.galois_point (p ≫ spec (algebraMap ℚ k)) C
    (fun g => (r g).left) (congrArg (fun m => m.left) t.id)
    (fun g l => congrArg (fun m => m.left) (t.mul g l))
    (fun g => MorphismProperty.Over.w _) (fun _ _ _ a => t.free_scheme a)
  haveI : NumberField F := NumberField.of_module_finite ℚ F
  letI : Algebra k F := (Spec.preimage (x ≫ p)).hom.toAlgebra
  have hx : x ≫ p = fieldExtensionMap F := (Spec.map_preimage _).symm
  haveI := fin F
  exact (infinite_after_extension t p prime.one_lt j x ((x ≫ p) ≫ y) e hj hx
    (by rw [Category.assoc,hy,Category.comp_id]) he).false

/-- Over any finite extension where the total space has a rational
point, the pulled-back prime cyclic torsor splits. -/
theorem finite_section {L : Type} [Field L] [Algebra k L] [NumberField L]
    (p : X ⟶ space k) [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (fin : FiniteOverExtensions p) (prime : Nat.Prime n) [IsFinite T.hom] (t : Torsor i r)
    (y : space L ⟶ T.left) (hy : y ≫ T.hom ≫ p = fieldExtensionMap L) :
    ∃ a : scalarExtension L p ⟶ T.left, a ≫ T.hom = extensionProjection L p := by
  let f := extensionProjection L p
  let q := extensionStructure L p
  let D := (etaleBaseChange f).obj T
  haveI : Etale (fieldExtensionMap (K := k) L) := finite_extension_etale k L
  haveI : Etale f := inferInstanceAs (Etale (pullback.fst p (fieldExtensionMap L)))
  haveI : Smooth q := inferInstanceAs (Smooth (pullback.snd p (fieldExtensionMap L)))
  haveI : IsProper q := inferInstanceAs (IsProper (pullback.snd p (fieldExtensionMap L)))
  haveI : IsIntegral (scalarExtension L p) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := p))
      L (fieldExtensionMap L)
  haveI : IsFinite D.hom := inferInstanceAs (IsFinite (pullback.snd T.hom f))
  let x : space L ⟶ scalarExtension L p := pullback.lift (y ≫ T.hom) (𝟙 _)
    ((Category.assoc ..).trans (hy.trans (Category.id_comp _).symm))
  have xf : x ≫ f = y ≫ T.hom := pullback.lift_fst ..
  let z := pullback.lift y x xf.symm
  have e : z ≫ D.hom ≫ q = 𝟙 _ :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ q) (pullback.lift_snd ..)).trans
      (pullback.lift_snd ..))
  obtain ⟨a,ha⟩ := pointed_section q (finite_after p fin L) prime (t.change f) z e
  refine ⟨a ≫ pullback.fst T.hom f,?_⟩
  have h : pullback.fst T.hom f ≫ T.hom = D.hom ≫ f := pullback.condition
  rw [Category.assoc,h,← Category.assoc,ha,Category.id_comp]

theorem geometric_section {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (p : X ⟶ space k) [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (fin : FiniteOverExtensions p) (prime : Nat.Prime n) [IsFinite T.hom] (t : Torsor i r) :
    ∃ a : scalarExtension Ω p ⟶ T.left, a ≫ T.hom = extensionProjection Ω p := by
  haveI : Surjective T.hom := by
    have h := t.surj
    rw [(Brauer.terminalTest _).hom_ext i (toTop T)] at h
    exact h
  haveI : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  haveI : Nonempty T.left := by
    obtain ⟨a,_⟩ := T.hom.surjective (Classical.arbitrary X)
    exact ⟨a⟩
  let q : T.left ⟶ space k := T.hom ≫ p
  obtain ⟨b⟩ := ZeroCycle.closed_exists q
  let L := T.left.residueField b.val
  letI : Algebra k L := (residueMap q b.val).toAlgebra
  haveI : Module.Finite k L := residueMap_finite q b
  haveI : NumberField L := NumberField.of_module_finite k L
  obtain ⟨a,ha⟩ := finite_section p fin prime t (L := L) (T.left.fromSpecResidueField b.val)
    (ZeroCycle.residue_over_base q b)
  let φ : L →ₐ[k] Ω := IsAlgClosed.lift
  have he : spec φ.toRingHom ≫ fieldExtensionMap (K := k) L = fieldExtensionMap Ω :=
    EtaleScheme.affine_over φ
  have eq : extensionProjection Ω p ≫ p =
      (extensionStructure Ω p ≫ spec φ.toRingHom) ≫ fieldExtensionMap L := by
    rw [Category.assoc,he]
    exact pullback.condition
  exact ⟨pullback.lift _ _ eq ≫ a,by rw [Category.assoc,ha]; exact pullback.lift_fst ..⟩

end Cyclic

end
end ConjectureE.SheafLift
