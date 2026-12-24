import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.SimpleRing.Basic

/-! # Matching the factors in a prescribed algebra of completions

An isomorphism of two finite products of extension fields determines
a bijection of their indices and a base-field isomorphism on each
corresponding pair of fields. This also distinguishes repeated factors.
-/

namespace ConjectureE.Transfer
noncomputable section

variable {F : Type} [Field F] {I J : Type} [Fintype I] [Fintype J]
    {A : I → Type} {B : J → Type} [∀ i, Field (A i)] [∀ j, Field (B j)]
    [∀ i, Algebra F (A i)] [∀ j, Algebra F (B j)]

omit [Fintype J] in
private theorem factor_of_product_equiv (f : (∀ i, A i) ≃ₐ[F] (∀ j, B j)) (j : J) :
    ∃ (i : I) (e : A i ≃ₐ[F] B j), ∀ x, f x j = e (x i) := by
  classical
  let g := (Pi.evalAlgHom F B j).comp f.toAlgHom
  have he : ∑ i, Pi.single (M := A) i (1 : A i) = 1 := by
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i (1 : ∀ i, A i)
  have ex : ∃ i, g (Pi.single i (1 : A i)) ≠ 0 := by
    by_contra! h
    have H := congrArg g he
    rw [map_sum,map_one,Finset.sum_eq_zero (fun i _ => h i)] at H
    exact zero_ne_one H
  obtain ⟨i,hi⟩ := ex
  have hg (x : ∀ i, A i) : g (Pi.single i (x i)) = g x := by
    apply mul_right_cancel₀ hi
    rw [← map_mul,← map_mul]
    congr 1
    funext a
    by_cases h : a = i
    · subst a
      simp only [Pi.mul_apply,Pi.single_eq_same]
    · simp only [Pi.mul_apply,Pi.single_eq_of_ne h,mul_zero]
  let e : A i →ₐ[F] B j :=
    { toFun := fun a => g (Pi.single i a)
      map_zero' := by rw [Pi.single_zero,map_zero]
      map_add' := fun x y => by rw [Pi.single_add,map_add]
      map_one' := (hg 1).trans (map_one g)
      map_mul' := fun x y => by rw [Pi.single_mul,map_mul]
      commutes' := fun a => (hg (algebraMap F (∀ i, A i) a)).trans (g.commutes a) }
  have onto : Function.Surjective e := by
    intro b
    obtain ⟨x,hx⟩ := f.surjective (Pi.single j b)
    refine ⟨x i, (hg x).trans ?_⟩
    change f x j = b
    rw [hx,Pi.single_eq_same]
  exact ⟨i,AlgEquiv.ofBijective e ⟨e.toRingHom.injective,onto⟩,fun x => (hg x).symm⟩

/-- Identify the completed fields one at a time, retaining the action
of the given product isomorphism on every tuple. -/
theorem match_field_factors (f : (∀ i, A i) ≃ₐ[F] (∀ j, B j)) :
    ∃ (σ : J ≃ I) (e : ∀ j, A (σ j) ≃ₐ[F] B j), ∀ j x, f x j = e j (x (σ j)) := by
  classical
  choose s a ha using factor_of_product_equiv f
  choose t b hb using factor_of_product_equiv f.symm
  have hs (j : J) : t (s j) = j := by
    by_contra h
    have H := ha j (f.symm (Pi.single j 1))
    rw [f.apply_symm_apply,hb,Pi.single_eq_same,Pi.single_eq_of_ne h,map_zero,map_zero] at H
    exact one_ne_zero H
  have ht (i : I) : s (t i) = i := by
    by_contra h
    have H := hb i (f (Pi.single i 1))
    rw [f.symm_apply_apply,ha,Pi.single_eq_same,Pi.single_eq_of_ne h,map_zero,map_zero] at H
    exact one_ne_zero H
  exact ⟨⟨s,t,hs,ht⟩,a,ha⟩

end
end ConjectureE.Transfer
