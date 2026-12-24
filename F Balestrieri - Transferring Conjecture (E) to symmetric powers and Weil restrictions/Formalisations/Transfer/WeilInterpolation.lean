import Transfer.WeilCycles
import ConjectureE.ZeroCycle.Effective
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Integral interpolation of the Weil transfer

Testing rational equivalence against an effective constant cycle suffices,
even when the two original classes are represented by signed cycles. The
argument uses forward differences in an abelian group and therefore does
not invert any integers in the target Chow group.
-/

open AlgebraicGeometry CategoryTheory
open FreeAbelianGroup (coeff)
open scoped Polynomial
noncomputable section

namespace ConjectureE.Transfer.Weil

/-- Additive maps commute with every iterated difference. -/
theorem map_diff {G H : Type*} [AddCommGroup G] [AddCommGroup H] (m : G →+ H)
    (f : ℤ → G) (d : ℕ) (u : ℤ) :
    m ((fwdDiff 1)^[d] f u) = (fwdDiff 1)^[d] (fun t => m (f t)) u := by
  simp only [fwdDiff_iter_eq_sum_shift,map_sum,map_zsmul]

/-- Recover the value at −1 from the values on the nonnegative integers. -/
theorem at_neg_one {G : Type*} [AddCommGroup G] (d : ℕ) (f g : ℤ → G)
    (hf : (fwdDiff 1)^[d] f = 0) (hg : (fwdDiff 1)^[d] g = 0)
    (h : ∀ n : ℕ, f n = g n) : f (-1) = g (-1) := by
  induction d generalizing f g with
  | zero =>
    change f = 0 at hf
    change g = 0 at hg
    rw [hf,hg]
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hf hg
    have H := ih (fwdDiff 1 f) (fwdDiff 1 g) hf hg (fun n => by
      unfold fwdDiff
      rw [← Nat.cast_succ,h,h])
    have e : f 0 = g 0 := by simpa using h 0
    simpa [fwdDiff,e] using H

namespace Splitting
open ZeroCycle
variable {K L : Type} [Field K] [Field L] {X R : Scheme.{0}}
    {p : X ⟶ Spec (.of K)} {q : R ⟶ Spec (.of L)}
    {I : Type} [Fintype I] {A : I → Type*} {B : Type*}
    (D : Splitting p q A B) [LocallyOfFiniteType p] [LocallyOfFiniteType q]

/-- At each closed point the multiplicity varies by an integer polynomial of
degree at most the number of embeddings. -/
theorem polynomial_coeff (z w : ZeroCycle X) (x : ClosedPoint R) :
    ∃ P : ℤ[X], P.natDegree ≤ Fintype.card I ∧
      ∀ t : ℤ, coeff x (D.cycle (z + t • w)) = P.eval t := by
  obtain ⟨b,rfl⟩ := D.target.onto x
  let c (i : I) := coeff ((D.source i).proj (D.split b i))
  let f (i : I) := Polynomial.C (c i z) + Polynomial.X * Polynomial.C (c i w)
  refine ⟨∏ i, f i,?_,?_⟩
  · apply (Polynomial.natDegree_prod_le _ f).trans
    calc
      _ ≤ ∑ _i : I, 1 := by
        apply Finset.sum_le_sum
        intro i _
        exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          (Polynomial.natDegree_mul_le.trans (by simp)))
      _ = _ := by simp
  · intro t
    rw [D.coeff_cycle,Polynomial.eval_prod]
    simp [f,c]

/-- The order bound on forward differences holds before passing to CH₀. -/
theorem cycle_diff (z w : ZeroCycle X) :
    (fwdDiff 1)^[Fintype.card I + 1] (fun t : ℤ => D.cycle (z + t • w)) = 0 := by
  funext u
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro x
  change coeff x _ = coeff x (0 : ZeroCycle R)
  obtain ⟨P,hP,h⟩ := D.polynomial_coeff z w x
  rw [map_zero,map_diff,funext h,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (Nat.lt_succ_of_le hP)]
  rfl

theorem interpolate {G : Type*} [AddCommGroup G] (m : ZeroCycle R →+ G)
    (x y : ZeroCycle X)
    (h : ∀ c ∈ effective X, m (D.cycle (x + c)) = m (D.cycle (y + c)))
    (c : ZeroCycle X) : m (D.cycle (x + c)) = m (D.cycle (y + c)) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := signed_parts c
  let f (u : ZeroCycle X) (t : ℤ) := m (D.cycle (u + a + t • b))
  have hd (u : ZeroCycle X) : (fwdDiff 1)^[Fintype.card I + 1] (f u) = 0 := by
    funext t
    unfold f
    rw [← map_diff,D.cycle_diff,Pi.zero_apply,map_zero,Pi.zero_apply]
  have e := at_neg_one _ _ _ (hd x) (hd y) (fun n => by
    unfold f
    rw [Nat.cast_smul_eq_nsmul,add_assoc,add_assoc]
    exact h _ ((effective _).add_mem ha ((effective _).nsmul_mem hb _)))
  simpa only [f, neg_one_smul,add_assoc,sub_eq_add_neg] using e

end Splitting
end ConjectureE.Transfer.Weil
