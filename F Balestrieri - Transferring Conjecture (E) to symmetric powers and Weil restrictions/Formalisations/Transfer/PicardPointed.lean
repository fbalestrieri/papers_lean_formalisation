import Transfer.PicardFibres
import Transfer.PicardLevel

/-! # Splitting pointed cyclic torsors using only finiteness over k -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.CyclicDetection
open SheafLift SheafLift.Cyclic Infinitesimal Brauer ProjectiveWeil WeilEvaluation
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] field_etale inverse_left inverse_additive Weil.projection_lfp

variable {k E F : Type} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    {X : Scheme.{0}} {p : X ⟶ space k} {n : ℕ}
    {T : (scalarExtension E p).Etale} {l : T ⟶ topTest _} {r : Label n → (T ⟶ T)}

variable {B : Type} [Field B] [NumberField B] [NumberField F]
    [Algebra F B] [CharZero k] [NumberField E] [Module.Finite k E] [IsGalois k E]

/-- A Galois point and a split point on a prime cyclic cover imply that
the algebraic Brauer quotient is infinite already over k. -/
theorem infinite_of_pair [NeZero n] [IsFinite T.hom] (t : Torsor l r) (hn : 1 < n)
    (x : space F ⟶ scalarExtension E p) (hx : x ≫ extensionStructure E p = fieldExtensionMap F)
    (z : space B ⟶ T.left) (hz : z ≫ T.hom = spec (algebraMap F B) ≫ x)
    (e : Gal(B/F) ≃* Label n)
    (he : ∀ g, z ≫ (r (e g)).left = spec g.toAlgHom.toRingHom ≫ z)
    (y : space F ⟶ T.left) (hy : (y ≫ T.hom) ≫ extensionStructure E p = fieldExtensionMap F) :
    Infinite (algebraicModulo p) := by
  classical
  haveI : Surjective T.hom := by
    have h := t.surj
    rw [(Brauer.terminalTest _).hom_ext l (toTop T)] at h
    exact h
  let w := Sum.elim (conjugatePoint x hx) (conjugatePoint (y ≫ T.hom) hy)
  obtain ⟨M,j,hj⟩ := lifts_at_level (U := T) (fun u => spec (algebraMap F B) ≫ w u)
  haveI : NumberField M := NumberField.of_module_finite ℚ M
  letI : Algebra B M := j.toAlgebra
  letI : Algebra F M := Algebra.compHom M (algebraMap F B)
  haveI : IsScalarTower F B M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℚ F M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : IsGalois F M := IsGalois.tower_top_of_isGalois ℚ F M
  haveI : Module.Finite F M := Module.Finite.of_restrictScalars_finite ℚ F M
  let g := e.symm (Multiplicative.ofAdd 1)
  let σ := g.liftNormal M
  let v := spec j.toRingHom ≫ z
  have hv : v ≫ T.hom = spec (algebraMap F M) ≫ x := by
    unfold v
    rw [Category.assoc,hz,← Category.assoc,spec_comp]
    rfl
  have hσ : v ≫ (r (Multiplicative.ofAdd 1)).left = spec σ.toAlgHom.toRingHom ≫ v := by
    have hg := he g
    rw [show e g = Multiplicative.ofAdd 1 from e.apply_symm_apply _] at hg
    unfold v
    rw [Category.assoc,hg,← Category.assoc,← Category.assoc,spec_comp,spec_comp]
    exact congrArg (fun f : B →+* M => spec f ≫ z)
      (RingHom.ext fun x => (g.liftNormal_commutes M x).symm)
  have hw (u) : ∃ a : space M ⟶ T.left, a ≫ T.hom = spec (algebraMap F M) ≫ w u := by
    obtain ⟨a,ha⟩ := hj u
    rw [← Category.assoc,spec_comp] at ha
    exact ⟨a,ha⟩
  exact infinite_of_lifts t hn σ x hx v hv hσ y hy (fun a => hw (.inl a)) (fun a => hw (.inr a))

/-- Over any finite Galois extension E/k, a prime cyclic torsor having
an E-point has a section if Br₁(X)/Br₀(X) is finite. -/
theorem pointed_section [Smooth (extensionStructure E p)] [QuasiCompact (extensionStructure E p)]
    [IsIntegral (scalarExtension E p)]
    (fin : Finite (algebraicModulo p)) (prime : Nat.Prime n) [IsFinite T.hom] (t : Torsor l r)
    (y : space E ⟶ T.left) (hy : y ≫ T.hom ≫ extensionStructure E p = 𝟙 _) :
    ∃ a : scalarExtension E p ⟶ T.left, a ≫ T.hom = 𝟙 _ := by
  haveI : NeZero n := ⟨prime.ne_zero⟩
  have card : Nat.card (Label n) = n := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)
  refine (t.integral_or_section (card.symm ▸ prime) (extensionStructure E p)).resolve_left ?_
  intro h
  haveI := finite_extension_etale ℚ E
  let C : EtaleScheme.Cover (scalarExtension E p) :=
    { X := T.left, p := T.hom, finite := inferInstance, etale := T.prop }
  obtain ⟨D,hD,nD,A,gal,j,x,e,hj,he⟩ := EtaleScheme.galois_point
    (extensionStructure E p ≫ spec (algebraMap ℚ E)) C
    (fun g => (r g).left) (congrArg (fun m => m.left) t.id)
    (fun g u => congrArg (fun m => m.left) (t.mul g u))
    (fun g => MorphismProperty.Over.w _) (fun _ _ _ a => t.free_scheme a)
  haveI : NumberField A := NumberField.of_module_finite ℚ A
  letI : Algebra E A := (Spec.preimage (x ≫ extensionStructure E p)).hom.toAlgebra
  letI : Algebra k A := Algebra.compHom A (algebraMap k E)
  haveI : IsScalarTower k E A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : x ≫ extensionStructure E p = fieldExtensionMap A := (Spec.map_preimage _).symm
  let z := spec (algebraMap E A) ≫ y
  have hz : (z ≫ T.hom) ≫ extensionStructure E p = fieldExtensionMap A := by
    unfold z
    rw [Category.assoc,Category.assoc,hy,Category.comp_id]
    rfl
  exact (infinite_of_pair t prime.one_lt x hx j hj e he z hz).false

end
end ConjectureE.Transfer.CyclicDetection
