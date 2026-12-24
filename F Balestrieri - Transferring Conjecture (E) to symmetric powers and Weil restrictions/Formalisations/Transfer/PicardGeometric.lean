import Transfer.PicardPointed

/-! # A geometric section over a finite Galois level -/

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

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} {n : ℕ} {E : Level k}
    {T : (scalarExtension E p).Etale} {l : T ⟶ topTest _} {r : Label n → (T ⟶ T)}

/-- Place an extension L of E at a Galois level over k while retaining the
specified embedding of E in the algebraic closure. -/
theorem level_of_extension [CharZero k] (E : Level k) (L : Type) [Field L]
    [Algebra E L] [Module.Finite E L] :
    ∃ (M : Level k) (u : E ≤ M) (f : L →+* M),
      f.comp (algebraMap E L) = (embedding u).toRingHom := by
  let Ω := AlgebraicClosure k
  letI : Algebra k L := Algebra.compHom L (algebraMap k E)
  haveI : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite k L := Module.Finite.trans E _
  let f : L →ₐ[E] Ω := IsAlgClosed.lift
  let j := f.restrictScalars k
  obtain ⟨M,hM⟩ := level_of_hom j
  have he (x : E) : j (algebraMap E L x) = x.val := f.commutes x
  have u : E ≤ M := by
    change E.toIntermediateField ≤ M.toIntermediateField
    intro x hx
    have he' : j (algebraMap E L ⟨x,hx⟩) = x := he ⟨x,hx⟩
    rw [← he']
    exact hM _
  refine ⟨M,u,(j.codRestrict M.toIntermediateField.toSubalgebra hM).toRingHom,?_⟩
  exact RingHom.ext fun x => Subtype.ext (he x)

variable [NumberField k]

theorem finite_section [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (fin : Finite (algebraicModulo p)) (prime : Nat.Prime n) [IsFinite T.hom] (t : Torsor l r)
    {M : Level k} (u : E ≤ M) (y : space M ⟶ T.left)
    (hy : y ≫ T.hom ≫ extensionStructure E p = spec (embedding u).toRingHom) :
    ∃ a : scalarExtension M p ⟶ T.left, a ≫ T.hom = scalarMap p (embedding u) := by
  let f := scalarMap p (embedding u)
  let q := extensionStructure M p
  let D := (etaleBaseChange f).obj T
  haveI : NumberField M := NumberField.of_module_finite k M
  haveI : Etale f := etale_arrow (down p u)
  haveI : Smooth q := inferInstanceAs (Smooth (pullback.snd p (fieldExtensionMap M)))
  haveI : IsProper q := inferInstanceAs (IsProper (pullback.snd p (fieldExtensionMap M)))
  haveI : IsIntegral (scalarExtension M p) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := p))
      M (fieldExtensionMap M)
  haveI : IsFinite D.hom := inferInstanceAs (IsFinite (pullback.snd T.hom f))
  let sq := scalarMap_square p (embedding u)
  have eq : (y ≫ T.hom) ≫ extensionStructure E p =
      𝟙 (space M) ≫ spec (embedding u).toRingHom := by rw [Category.assoc,hy,Category.id_comp]
  let x := sq.lift _ _ eq
  have xf : x ≫ f = y ≫ T.hom := sq.lift_fst ..
  let z := pullback.lift y x xf.symm
  have h : z ≫ D.hom ≫ q = 𝟙 _ :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ q) (pullback.lift_snd ..)).trans
      (sq.lift_snd ..))
  obtain ⟨a,ha⟩ := CyclicDetection.pointed_section fin prime (t.change f) z h
  refine ⟨a ≫ pullback.fst T.hom f,?_⟩
  have hg : pullback.fst T.hom f ≫ T.hom = D.hom ≫ f := pullback.condition
  rw [Category.assoc,hg,← Category.assoc,ha,Category.id_comp]

/-- The pullback of a prime cyclic torsor at a finite level has a section
over the algebraic closure, under finiteness over k alone. -/
theorem geometric_section [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (fin : Finite (algebraicModulo p)) (prime : Nat.Prime n) [IsFinite T.hom] (t : Torsor l r) :
    ∃ a : geometricSpace p ⟶ T.left, a ≫ T.hom = toLevel p E := by
  haveI : Surjective T.hom := by
    have h := t.surj
    rw [(Brauer.terminalTest _).hom_ext l (toTop T)] at h
    exact h
  haveI : IsIntegral (scalarExtension E p) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := p))
      E (fieldExtensionMap E)
  haveI : IsProper (extensionStructure E p) :=
    inferInstanceAs (IsProper (pullback.snd p (fieldExtensionMap E)))
  haveI : Nonempty T.left := by
    obtain ⟨a,_⟩ := T.hom.surjective (Classical.arbitrary (scalarExtension E p))
    exact ⟨a⟩
  let q : T.left ⟶ space E := T.hom ≫ extensionStructure E p
  obtain ⟨b⟩ := ZeroCycle.closed_exists q
  let L : Type := T.left.residueField b.val
  letI : Algebra E L := (residueMap q b.val).toAlgebra
  haveI : Module.Finite E L := residueMap_finite q b
  obtain ⟨M,u,f,hf⟩ := level_of_extension E L
  let y := spec f ≫ T.left.fromSpecResidueField b.val
  have hy : y ≫ T.hom ≫ extensionStructure E p = spec (embedding u).toRingHom := by
    have h : T.left.fromSpecResidueField b.val ≫ q = spec (algebraMap E L) :=
      ZeroCycle.residue_over_base q b
    change (spec f ≫ _) ≫ q = _
    rw [Category.assoc,h,spec_comp,hf]
  obtain ⟨a,ha⟩ := CyclicDetection.finite_section fin prime t u y hy
  exact ⟨toLevel p M ≫ a,by rw [Category.assoc,ha]; exact down_level p u⟩

theorem split_at_level [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (fin : Finite (algebraicModulo p)) (prime : Nat.Prime n)
    (F : Level k) {ζ : F} (h : IsPrimitiveRoot ζ n)
    (z : global (nextObj (rootsOfUnity (scalarExtension F p) n))) :
    ∃ b : global (mid (rootsOfUnity (geometricSpace p) n)),
      atTest (proj _) _ b = globalNext n (toLevel p F) z := by
  haveI : NumberField F := NumberField.of_module_finite k F
  haveI : NeZero n := ⟨prime.ne_zero⟩
  haveI : Smooth (extensionStructure F p) :=
    inferInstanceAs (Smooth (pullback.snd p (fieldExtensionMap F)))
  obtain ⟨N⟩ := LocalModels.global_model z (KummerChart.around z (extensionStructure F p) prime.pos)
  have he : N.l = toTop N.T := (Brauer.terminalTest _).hom_ext _ _
  haveI : IsFinite N.T.hom := by
    have H := N.finite
    rw [he] at H
    exact H
  obtain ⟨a,ha⟩ := CyclicDetection.geometric_section fin prime (translations (extensionStructure F p) h N)
  exact section_next n (toLevel p F) z N.x N.eq a ha

/-- Prime Kummer vanishing with no finiteness hypothesis on extensions. -/
theorem prime_first [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (fin : Finite (algebraicModulo p)) (prime : Nat.Prime n) :
    FirstZero p n := by
  obtain ⟨E,ζ,hζ⟩ := primitive_level k prime.pos
  apply first_zero_of_lift
  intro z
  obtain ⟨F,u,x,t,ht⟩ := ChartAt.finite_first (p := p) E prime.pos z
  obtain ⟨b,hb⟩ := CyclicDetection.split_at_level fin prime F
    (hζ.map_of_injective (embedding u).injective) x
  exact ⟨b - t,by rw [map_sub,hb,ht,sub_sub_cancel]⟩

end
end ConjectureE.Transfer.CyclicDetection
