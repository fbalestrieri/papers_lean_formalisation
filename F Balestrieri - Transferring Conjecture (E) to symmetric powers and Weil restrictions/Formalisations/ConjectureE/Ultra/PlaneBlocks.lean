import ConjectureE.Ultra.PlaneDiagonal

/-! # Coefficient blocks and the cost of the off-diagonal conditions -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
variable {F R : Type} [Field F] [CommRing R] [Algebra F[X] R] (b : PowerBasis F[X] R)

variable {A B m : ℕ}

abbrev Block (d A : ℕ) := Fin d × Fin A

def term (i : Block b.dim A) : R := x F R ^ i.2.val * b.basis i.1

def series (c : Fin A → F) := ∑ i : Fin A, C (c i) * X^i.val

theorem series_coeff (c : Fin A → F) (i : Fin A) : (series c).coeff i = c i := by
  rw [series,finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow]
    simp [show i.val ≠ j.val from fun he => hj (Fin.ext he.symm)]
  · simp

theorem series_bound (c : Fin A → F) : (series c).natDegree ≤ A := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (by simp [i.isLt.le])

def combination (c : Block b.dim A → F) : R :=
  ∑ i, base F R (series (fun r => c (i,r))) * b.basis i

variable [Algebra F R] [IsScalarTower F F[X] R]

theorem combination_eq (c : Block b.dim A → F) :
    combination b c = ∑ i : Block b.dim A, algebraMap F R (c i) * term b i := by
  rw [combination,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [series,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow,base_C,mul_assoc]
  rfl

omit [Algebra F R] [IsScalarTower F F[X] R] in
theorem coef_combination (c : Block b.dim A → F) (i : Fin b.dim) :
    coef b i (combination b c) = series (fun r => c (i,r)) := by
  simp only [combination,map_sum,coef_mul_base,coef_basis,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem term_independent (A : ℕ) :
    LinearIndependent F (term (A := A) b) := by
  rw [Fintype.linearIndependent_iff]
  intro c he i
  simp only [Algebra.smul_def] at he
  rw [← combination_eq] at he
  have H := coef_combination b c i.1
  rw [he,map_zero] at H
  have h := series_coeff (fun r => c (i.1,r)) i.2
  rw [← H,coeff_zero] at h
  exact h.symm

omit [Algebra F R] [IsScalarTower F F[X] R] in
theorem term_bound (i : Block b.dim A) : Bound b A (term b i) :=
  ((bound_basis b i.1).mul_x _).mono (by simp [i.2.isLt.le])

omit [Algebra F R] [IsScalarTower F F[X] R] in
theorem combination_bound (c : Block b.dim A → F) : Bound b A (combination b c) := by
  intro i
  rw [coef_combination]
  exact series_bound _

abbrev ArrayIndex (d A B : ℕ) := Block d A × Block d B

variable (D : Derivation F R R)

def column (c : ArrayIndex b.dim A B → F) (n : ℕ) (j : Fin b.dim) :=
  ∑ i : Block b.dim A, base F R (series (fun r => c (i,j,r))) * D^[n] (term b i)

omit [IsScalarTower F F[X] R] in
theorem column_add (c c' : ArrayIndex b.dim A B → F) (n : ℕ) (j : Fin b.dim) :
    column b D (c+c') n j = column b D c n j + column b D c' n j := by
  simp only [column,series,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

variable [Nontrivial R]

def equation (t : Fin b.dim → R) (c : ArrayIndex b.dim A B → F) (n : ℕ) (j : Fin b.dim) :=
  column b D c n j - t j * column b D c n (topIndex b)

omit [IsScalarTower F F[X] R] in
theorem equation_add (t : Fin b.dim → R) (c c' : ArrayIndex b.dim A B → F)
    (n : ℕ) (j : Fin b.dim) :
    equation b D t (c+c') n j = equation b D t c n j + equation b D t c' n j := by
  rw [equation,equation,equation,column_add,column_add]
  ring

/-- For fixed B and multiplicity, the number of powers of x that
occur in one equation grows at most as A plus a constant. -/
theorem equation_cost (t : Fin b.dim → R) (B m : ℕ) :
    ∃ K : ℕ, ∀ {A : ℕ} (c : ArrayIndex b.dim A B → F) (n : ℕ), n < m →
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
end ConjectureE.Ultra
