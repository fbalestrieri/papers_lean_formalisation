import Transfer.SymmetricMapTuple

/-! # Descent of the unordered tuple to the ground field -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer.SymmetricMap
open ZeroCycle SheafLift Symmetric.Atlas
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k L K F M : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Field K]
    [Field F] [Field M] [Algebra L K] [Module.Finite L K] [Algebra L F]
    {m : ℕ} {X Y S T : Scheme.{0}}

variable [Algebra k L] {p : X ⟶ space k} {s : Y ⟶ space L} {σ : Type}

namespace Family
variable (D : Family p s K)
variable (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i]
local notation "ε" => (∅ : Set (Equiv.Perm (Fin m)))
local notation "G" => (Set.univ : Set (Equiv.Perm (Fin m)))
local notation "P" => globalQuotient p (i := i) ε
local notation "Q" => globalQuotient p (i := i) G
local notation "π" => ZeroCycle.projection F s
local notation "r" => structureMap F s

omit [CharZero k] [CharZero L] [Module.Finite L K] in
theorem value_congr [Algebra L M] {x y : space M ⟶ Y} {a b : K →ₐ[L] M}
    {hx : x ≫ s = toBase L M} {hy : y ≫ s = toBase L M}
    (h : x = y) (e : a = b) : D.value x hx a = D.value y hy b := by
  subst y b
  rfl

variable [Nonempty (Fin m)]

theorem quotient_eq (hm : Module.finrank L K = m) (e : Fin m ≃ (K →ₐ[L] F))
    (x y : space M ⟶ extended F s) (h : x ≫ π = y ≫ π) :
    x ≫ D.quotient i e = y ≫ D.quotient i e := by
  let c := Spec.preimage ((x ≫ π) ≫ s)
  letI : Algebra L M := c.hom.toAlgebra
  have hx : (x ≫ π) ≫ s = toBase L M := (Spec.map_preimage _).symm
  have hy : (y ≫ π) ≫ s = toBase L M := h ▸ hx
  have ht (z : space M ⟶ extended F s) (hz : (z ≫ π) ≫ s = toBase L M) :
      (z ≫ r) ≫ toBase L F = toBase L M := by
    rw [Category.assoc,← pullback.condition,← Category.assoc]
    exact hz
  obtain ⟨a,ha⟩ := as_algHom _ (ht x hx)
  obtain ⟨b,hb⟩ := as_algHom _ (ht y hy)
  let A := Equiv.ofBijective _ (post_bijective hm e a)
  let B := Equiv.ofBijective _ (post_bijective hm e b)
  rw [quotient,← Category.assoc,← Category.assoc,ordered_fibre]
  refine ⟨B.trans A.symm,fun j => ?_⟩
  rw [D.coordinate i e y hy b hb,D.coordinate i e x hx a ha]
  exact D.value_congr h.symm (A.apply_symm_apply (B j)).symm

variable [Smooth s] [IsProper p] [Module.Finite L F]

theorem overlap_eq (hm : Module.finrank L K = m) (e : Fin m ≃ (K →ₐ[L] F)) :
    pullback.fst π π ≫ D.quotient i e = pullback.snd π π ≫ D.quotient i e := by
  haveI := etale (L := L) (F := F)
  haveI : Etale π := inferInstanceAs (Etale (pullback.fst s (toBase L F)))
  haveI : ∀ x : ↥(pullback π π), IsDomain ((pullback π π).presheaf.stalk x) :=
    EtaleScheme.stalk_over_field (pullback.fst π π ≫ π ≫ s)
  haveI := isReduced_of_isReduced_stalk (pullback π π)
  haveI := (BrauerGeometry.Quotient.projective p i m).proper _
  apply ext_of_fromSpecResidueField_eq _ _ (quotientStructure p (i := i) G) Set.univ dense_univ
  · intro x _
    rw [← Category.assoc,← Category.assoc]
    exact D.quotient_eq i hm e _ _ (by rw [Category.assoc,Category.assoc,pullback.condition])
  rw [Category.assoc,Category.assoc,D.quotient_over,
    ← Category.assoc (pullback.fst _ _) π,pullback.condition,Category.assoc]

theorem descend (hm : Module.finrank L K = m) (e : Fin m ≃ (K →ₐ[L] F)) :
    ∃ g : Y ⟶ Q, g ≫ quotientStructure p (i := i) G = s ≫ toBase k L ∧
      π ≫ g = D.quotient i e := by
  haveI := etale (L := L) (F := F)
  haveI : Surjective (toBase L F) := ⟨Function.surjective_to_subsingleton _⟩
  haveI : EffectiveEpi π := inferInstanceAs (EffectiveEpi (pullback.fst s (toBase L F)))
  have h {Z : Scheme.{0}} (a b : Z ⟶ extended F s) (hab : a ≫ π = b ≫ π) :
      a ≫ D.quotient i e = b ≫ D.quotient i e := by
    have H := congrArg (pullback.lift _ _ hab ≫ ·) (D.overlap_eq i hm e)
    change _ ≫ _ ≫ _ = _ ≫ _ ≫ _ at H
    rwa [← Category.assoc,pullback.lift_fst,← Category.assoc,pullback.lift_snd] at H
  refine ⟨EffectiveEpi.desc π _ h,?_,EffectiveEpi.fac π _ h⟩
  rw [← cancel_epi π,← Category.assoc,EffectiveEpi.fac,D.quotient_over]

end Family

end
end ConjectureE.Transfer.SymmetricMap
