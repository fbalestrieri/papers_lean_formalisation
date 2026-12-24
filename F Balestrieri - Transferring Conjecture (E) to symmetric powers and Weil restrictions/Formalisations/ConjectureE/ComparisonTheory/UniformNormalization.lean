import ConjectureE.GeometricCohomology.FlatProjection

/-! # Noether normalization uniform in a finite set of perturbations -/

namespace ConjectureE.ComparisonTheory.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open ConjectureE.Projection
variable {k A D : Type} [Field k] [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    {n : ℕ}

local notation "Poly" i:arg => MvPolynomial (Fin i) k
local notation "evals" => MvPolynomial.aeval (R := k)

variable {ι J : Type} [Fintype ι] [Fintype J]

theorem integral_of_image (f : A →ₐ[k] D) {s : Set A} {t : Set D}
    (h : ∀ a ∈ s, f a ∈ Algebra.adjoin k t) {a : A} (ha : IsIntegral (Algebra.adjoin k s) a) :
    IsIntegral (Algebra.adjoin k t) (f a) := by
  have he : Algebra.adjoin k s ≤ (Algebra.adjoin k t).comap f := Algebra.adjoin_le h
  let g := (f.comp (Algebra.adjoin k s).val).codRestrict (Algebra.adjoin k t)
    (fun z => he z.property)
  exact IsIntegral.map_of_comp_eq g.toRingHom f.toRingHom rfl ha

local notation "Vars" J:arg R:arg => MvPolynomial J R

def terms (J : Type) (x : ι → A) : Set (Vars J A) :=
  Set.range MvPolynomial.X ∪ Set.range (fun i => MvPolynomial.C (x i))

omit [Fintype ι] [Fintype J] in
theorem integral_polynomial (x : ι → A)
    (h : ∀ a : A, IsIntegral (Algebra.adjoin k (Set.range x)) a) (P : Vars J A) :
    IsIntegral (Algebra.adjoin k (terms J x)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    let f := IsScalarTower.toAlgHom k A (Vars J A)
    apply integral_of_image f _ (h a)
    rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨i,rfl⟩)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul_X _ i h => exact h.mul (integral_in (Set.mem_union_left _ ⟨i,rfl⟩))

omit [Fintype J] in
/-- The exponents work simultaneously at every parameter. -/
theorem universal [Algebra.FiniteType k A] [Nontrivial A]
    (x : ι → A) (z : ι → Vars J A)
    (h : ∀ a : A, IsIntegral (Algebra.adjoin k (Set.range x)) a) :
    ∃ N : ι → ℕ, (∀ i, 1 < N i) ∧ ∀ t : J → k,
      (evals (fun i => MvPolynomial.eval (algebraMap k A ∘ t) (z i) - x i ^ N i)).toRingHom.Finite := by
  let y (i : ι) := (MvPolynomial.C (x i) : Vars J A)
  have he : ∀ a : Vars J A, IsIntegral (Algebra.adjoin k
      (Set.range MvPolynomial.X ∪ y '' (Finset.univ : Finset ι))) a := by
    rw [Finset.coe_univ,Set.image_univ]
    exact integral_polynomial x h
  obtain ⟨N,hN,hf⟩ := change_many y z Finset.univ he
  rw [Finset.coe_univ,Set.image_univ] at hf
  refine ⟨N,hN,fun t => (finite_parameters _).mpr ?_⟩
  let f := (MvPolynomial.aeval (R := A) (algebraMap k A ∘ t)).restrictScalars k
  have fC (a : A) : f (MvPolynomial.C a) = a := MvPolynomial.eval_C a
  intro a
  rw [← fC a]
  apply integral_of_image f _ (hf _)
  rintro _ (⟨j,rfl⟩ | ⟨i,rfl⟩)
  · change MvPolynomial.aeval (R := A) (algebraMap k A ∘ t) (MvPolynomial.X j) ∈ _
    rw [MvPolynomial.aeval_X]
    exact Subalgebra.algebraMap_mem _ (t j)
  · apply Algebra.subset_adjoin
    refine ⟨i,?_⟩
    rw [map_sub,map_pow,show f (y i) = x i from fC _]
    rfl

end
end ConjectureE.ComparisonTheory.Projection
