import ConjectureE.Hilbert.JetLimit
import Mathlib.LinearAlgebra.Lagrange
import ConjectureE.Hilbert.UniformDenominator

/-! # Extracting a rational leading coefficient from a cluster of integer values -/

open Polynomial Filter Topology
namespace ConjectureE.Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {d : ℕ} {u : ℝ[X]} {α : Type} {l : Filter α}

theorem reflection {K : Type} [Field K] (p : K[X]) (h : p.natDegree ≤ d)
    {t : K} (ht : t ≠ 0) : eval t (reflect d p) = t ^ d * eval t⁻¹ p := by
  letI : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  have he := eval₂_reflect_mul_pow (RingHom.id K) t⁻¹ d p h
  rw [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id,inv_pow,← div_eq_mul_inv] at he
  rw [(div_eq_iff (pow_ne_zero _ ht)).mp he,mul_comm]

def differences (S : Finset ℕ) (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∏ j ∈ S.erase i, (v i - v j)

/-- Lagrange interpolation at translated nodes. Their pairwise
differences are fixed integers, independent of the translation. -/
theorem leading_on_shifts (S : Finset ℕ) (hs : S.card = d+1) (v : ℕ → ℤ)
    (hv : Function.Injective v) (t : ℝ) (hu : u.natDegree ≤ d) :
    ∑ i ∈ S, eval (t + v i) (reflect d u) / (differences S v i : ℝ) = eval 0 u := by
  let f (i : ℕ) := t + v i
  have inj : Set.InjOn f S := fun _ _ _ _ h => hv (Int.cast_injective (add_left_cancel h))
  have hd : (reflect d u).degree < (S.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by
      have h := (natDegree_reflect_le (N := d) (p := u)).trans (max_le le_rfl hu)
      exact_mod_cast h.trans_lt (by omega : d < S.card))
  have eq := Lagrange.coeff_eq_sum inj hd
  rw [hs,Nat.add_sub_cancel,coeff_reflect,revAt_le le_rfl,tsub_self,coeff_zero_eq_eval_zero] at eq
  rw [eq]
  simp only [f,add_sub_add_left_eq_sub,differences,Int.cast_prod,Int.cast_sub]

/-- If the values on d+1 fixed shifts approach a polynomial and have
bounded denominators, the coefficient of degree d is rational. -/
theorem rational_from_shifts [l.NeBot] (S : Finset ℕ) (hs : S.card = d+1)
    (v : ℕ → ℤ) (hv : Function.Injective v) (t : α → ℝ) (hu : u.natDegree ≤ d)
    (x : ℕ → α → ℝ) (hx : ∀ i ∈ S, CommonDenominator l (x i))
    (near : ∀ i ∈ S, Tendsto (fun a => x i a - eval (t a + v i) (reflect d u)) l (𝓝 0)) :
    ∃ r : ℚ, (r : ℝ) = eval 0 u := by
  let c (i : ℕ) := (differences S v i : ℝ)
  have h := CommonDenominator.sum S (fun i a => x i a / c i)
    (fun i hi => (hx i hi).div_int (differences S v i))
  refine h.rational_limit ?_
  have H := tendsto_finsetSum S (fun i hi => (near i hi).div_const (c i))
  simp only [zero_div,Finset.sum_const_zero] at H
  have E := H.add_const (eval 0 u)
  rw [zero_add] at E
  apply E.congr
  intro a
  simp only [sub_div,Finset.sum_sub_distrib,c,leading_on_shifts S hs v hv _ hu,sub_add_cancel]

theorem rational_branch [l.NeBot] {F : ℝ[X][X]} {z : ℝ}
    (j : Jet F z d u) (simple : eval z (fibre F 0).derivative ≠ 0)
    (S : Finset ℕ) (hs : S.card = d+1) (v : ℕ → ℤ) (hv : Function.Injective v)
    (t : α → ℝ) (ht : Tendsto t l atTop) (y : ℕ → α → ℝ)
    (hy : ∀ i ∈ S, Tendsto (y i) l (𝓝 z))
    (roots : ∀ i ∈ S, ∀ᶠ a in l, eval (y i a) (fibre F (t a + v i)⁻¹) = 0)
    (denom : ∀ i ∈ S, CommonDenominator l (fun a => (t a + v i) ^ d * y i a)) :
    ∃ r : ℚ, (r : ℝ) = z := by
  rw [← j.center]
  refine rational_from_shifts S hs v hv t j.degree _ denom fun i hi => ?_
  have H : Tendsto (fun a => t a + (v i : ℝ)) l atTop := tendsto_atTop_add_const_right _ _ ht
  apply (j.limit simple H (hy i hi) (roots i hi)).congr'
  filter_upwards [H.eventually (eventually_gt_atTop 0)] with a ha
  rw [reflection u j.degree ha.ne',mul_sub]

end
end ConjectureE.Hilbert
