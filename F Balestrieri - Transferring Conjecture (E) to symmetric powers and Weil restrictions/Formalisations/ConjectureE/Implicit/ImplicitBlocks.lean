import ConjectureE.Implicit.BoundedCoefficients

/-! # Block variables for the linear part of the curve equations -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
variable {R S I : Type} [CommRing R] [CommRing S] [Algebra R[X] S] (b : PowerBasis R[X] S)

variable {n : ℕ}

def select (i : Grid b n) (r m : ℕ) :=
  if r ≤ i.1.val ∧ i.1.val < r+m then axis b (i.1.val-r) i.2 else 0

def block (r m : ℕ) : MvPolynomial (Grid b n) S :=
  ∑ i, C (select b i r m) * X i

theorem block_bound {r m k : ℕ} (hm : m ≤ k+1) :
    Slim b k (block b r m : MvPolynomial (Grid b n) S) := by
  apply Slim.sum
  intro i _
  apply Slim.variable_mul
  rw [select]
  split
  · exact (axis_bound b _ _).mono (by omega)
  exact bound_zero

theorem block_origin (r m : ℕ) :
    constantCoeff (block b r m : MvPolynomial (Grid b n) S) = 0 := by
  simp [block]

theorem block_linear (i : Grid b n) (r m : ℕ) :
    linear i (block b r m) = select b i r m := by
  rw [linear_eq,block,coeff_sum]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj => by rw [coeff_mul_X',if_neg (by simp [hj])]) |>.trans
  rw [coeff_mul_X',if_pos (by simp),tsub_self,coeff_C,if_pos rfl]

omit [CommRing R] [CommRing S] [Algebra R[X] S] in
theorem triangular {F : Type} [Field F] {ι : Type} [Fintype ι] (level : ι → ℕ)
    (n : ℕ) (bound : ∀ i, level i ≤ n) (A : ι → ι → F)
    (diag : ∀ i, A i i ≠ 0)
    (upper : ∀ i j, i ≠ j → level i ≤ level j → A i j = 0)
    {v : ι → F} (h : ∀ j, ∑ i, v i * A i j = 0) : v = 0 := by
  classical
  have H (m : ℕ) (j : ι) (hj : n - level j = m) : v j = 0 := by
    induction m using Nat.strong_induction_on generalizing j with
    | h m ih =>
      have he := h j
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at he
      · exact (mul_eq_zero.mp he).resolve_right (diag j)
      intro i _ ne
      by_cases hi : level i ≤ level j
      · rw [upper i j ne hi,mul_zero]
      have := bound i
      rw [ih (n - level i) (by omega) i rfl,zero_mul]
  exact funext fun j => H _ j rfl

section

variable {i : I} (p q : MvPolynomial I S)

theorem linear_add : linear i (p+q) = linear i p + linear i q := by
  simp only [linear,map_add]

theorem linear_sub : linear i (p-q) = linear i p - linear i q := by
  simp only [linear,map_sub]

theorem linear_mul : linear i (p*q) =
    linear i p * constantCoeff q + constantCoeff p * linear i q := by
  simp only [linear,pderiv_mul,map_add,map_mul]

theorem linear_pow (m : ℕ) :
    linear i (p^m) = m * constantCoeff p ^ (m-1) * linear i p := by
  simp only [linear,pderiv_pow,map_mul,map_natCast,map_pow]

theorem linear_C (z : S) : linear i (C z) = 0 := by
  simp [linear]

end

end
end ConjectureE.Implicit
