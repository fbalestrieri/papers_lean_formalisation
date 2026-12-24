import ConjectureE.LocalPoints.CurveHeight
import ConjectureE.LocalPoints.FibreDiagonal

/-! # Blocks of functions of bounded degree -/

namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] {p : ℕ}

open Filter

open Polynomial

namespace Plane
variable [Algebra ℤ[X] R] (b : PowerBasis ℤ[X] R)

variable {A B m : ℕ}

abbrev Block (d A : ℕ) := Fin d × Fin A

def term (i : Block b.dim A) : R := x R ^ i.2.val * b.basis i.1

def series (c : Fin A → ℤ) := ∑ i : Fin A, C (c i) * X^i.val

theorem series_coeff (c : Fin A → ℤ) (i : Fin A) : (series c).coeff i = c i := by
  rw [series,finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow]
    simp [show i.val ≠ j.val from fun he => hj (Fin.ext he.symm)]
  · simp

theorem series_bound (c : Fin A → ℤ) : (series c).natDegree ≤ A := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (by simp [i.isLt.le])

def combination (c : Block b.dim A → ℤ) : R :=
  ∑ i, base R (series (fun r => c (i,r))) * b.basis i

theorem combination_eq (c : Block b.dim A → ℤ) :
    combination b c = ∑ i : Block b.dim A, (c i : R) * term b i := by
  rw [combination,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [series,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow,show C (c (i,j)) = (c (i,j) : ℤ[X]) from map_intCast C _,map_intCast,
    mul_assoc]
  rfl

theorem coef_combination (c : Block b.dim A → ℤ) (i : Fin b.dim) :
    coef b i (combination b c) = series (fun r => c (i,r)) := by
  simp only [combination,map_sum,coef_mul_base,coef_basis,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem term_independent (A : ℕ) :
    Independent Finset.univ (term (A := A) b) := by
  intro c he i _
  rw [← combination_eq] at he
  have H := coef_combination b c i.1
  rw [he,map_zero] at H
  have h := series_coeff (fun r => c (i.1,r)) i.2
  rw [← H,coeff_zero] at h
  exact h.symm

theorem term_bound (i : Block b.dim A) : Bound b A (term b i) :=
  ((bound_basis b i.1).mul_x _).mono (by simp [i.2.isLt.le])

theorem combination_bound (c : Block b.dim A → ℤ) : Bound b A (combination b c) := by
  intro i
  rw [coef_combination]
  exact series_bound _

abbrev ArrayIndex (d A B : ℕ) := Block d A × Block d B

variable (D : Derivation ℤ R R)

def column (c : ArrayIndex b.dim A B → ℤ) (n : ℕ) (j : Fin b.dim) :=
  ∑ i : Block b.dim A, base R (series (fun r => c (i,j,r))) * D^[n] (term b i)

theorem column_add (c c' : ArrayIndex b.dim A B → ℤ) (n : ℕ) (j : Fin b.dim) :
    column b D (c+c') n j = column b D c n j + column b D c' n j := by
  simp only [column,series,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

variable [Nontrivial R]

def equation (t : Fin b.dim → R) (c : ArrayIndex b.dim A B → ℤ) (n : ℕ) (j : Fin b.dim) :=
  column b D c n j - t j * column b D c n (topIndex b)

theorem equation_add (t : Fin b.dim → R) (c c' : ArrayIndex b.dim A B → ℤ)
    (n : ℕ) (j : Fin b.dim) :
    equation b D t (c+c') n j = equation b D t c n j + equation b D t c' n j := by
  rw [equation,equation,equation,column_add,column_add]
  ring

/-- For fixed B and multiplicity, the number of powers of x that
occur in one equation grows at most as A plus a constant. -/
theorem equation_cost (t : Fin b.dim → R) (B m : ℕ) :
    ∃ K : ℕ, ∀ {A : ℕ} (c : ArrayIndex b.dim A B → ℤ) (n : ℕ), n < m →
      ∀ j, Bound b (A+K) (equation b D t c n j) := by
  obtain ⟨L,hL⟩ := derivative_cost b D
  obtain ⟨T,hT⟩ := finite_bound b t
  obtain ⟨C,hC⟩ := mul_cost b
  refine ⟨B + m*L + T + C,?_⟩
  intro A c n hn j
  have H (s : Fin b.dim) : Bound b (B + (A + m*L)) (column b D c n s) := by
    refine Bound.sum _ _ fun i _ => Bound.mul_base ?_ (series_bound _)
    exact ((term_bound b i).iter hL n).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn.le) _)
  exact ((H j).mono (by omega)).sub ((hC (hT j) (H (topIndex b))).mono (by omega))

end Plane
end
end ConjectureE.LocalPoints
