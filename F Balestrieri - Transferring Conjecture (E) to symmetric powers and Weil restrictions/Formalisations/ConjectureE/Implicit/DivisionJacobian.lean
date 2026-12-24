import ConjectureE.Implicit.DivisionEquation

/-! # Triangularity of the polynomial division system -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
namespace Deformation
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R[X] S] (b : PowerBasis R[X] S)

variable (t w : R) (G : S) (m N D : ℕ)

variable {n : ℕ}

theorem top_axis (i j : Grid b n) :
    part b j (axis b i.1.val i.2) = if j = i then 1 else 0 := by
  simp only [part_axis,Prod.ext_iff,Fin.ext_iff]

theorem top_line (i j : Grid b n) (h : i.1.val ≤ j.1.val) (e : ℕ) (he : e+1 = i.1.val) :
    part b j (line t S * axis b e i.2) = if j = i then 1 else 0 := by
  rw [line,sub_mul,map_sub,show scalar S t = base R S (Polynomial.C t) from rfl,
    part_scalar,part_axis,if_neg (by omega),mul_zero,sub_zero]
  have eq : x R S * axis b e i.2 = axis b i.1.val i.2 := by
    rw [axis,axis,← he,pow_succ',mul_assoc]
  rw [eq,top_axis]

theorem top_select (i j : Grid b n) (h : i.1.val ≤ j.1.val) :
    part b j (line t S * (x R S ^ N) ^ m * select b i (m*N+1) D) =
      if m*N+1 ≤ i.1.val ∧ i.1.val < m*N+1+D then (if j = i then 1 else 0) else 0 := by
  rw [select]
  split
  · rw [mul_assoc,axis,← mul_assoc ((x R S ^ N)^m),← pow_mul,← pow_add]
    exact top_line b t i j h _ (by rw [mul_comm N m]; omega)
  rw [mul_zero,map_zero]

variable {F : Type} [Field F] (a : R →+* F) (hw : a w = 0)

include hw in
theorem part_target (j : Grid b n) (z : S) :
    a (part b j (target t w G * z)) = a (part b j (line t S * z)) := by
  rw [target,add_mul,mul_assoc,show scalar S w = base R S (Polynomial.C w) from rfl,
    map_add,part_scalar,map_add,map_mul a w,hw,zero_mul,add_zero]

include hw in
theorem entries (i j : Vars b m N D) (h : i.1.val ≤ j.1.val) :
    a (part b j (linear i (system b t w G m N D))) =
      (if i.1.val < m*N+1 then (if j = i then 1 else 0) else 0) +
      (if (m+1)*N+1 ≤ i.1.val ∧ i.1.val < (m+1)*N+1+(D+1) then
        (if j = i then 1 else 0) else 0) -
      (m+1 : ℕ) * (if m*N+1 ≤ i.1.val ∧ i.1.val < m*N+1+N then
        (if j = i then 1 else 0) else 0) := by
  rw [system_linear,map_sub,map_add,map_sub,map_add,part_target b t w G a hw,
    source,top_select b t (m+1) N _ i j h]
  have eq (z : S) : line t S * (((m+1 : ℕ) : S) * (x R S ^ N)^m * z) =
      (m+1) • (line t S * (x R S ^ N)^m * z) := by
    rw [nsmul_eq_mul]
    ring
  rw [eq,map_nsmul,map_nsmul,nsmul_eq_mul,top_select b t m N N i j h]
  have he : part b j (select b i 0 (m*N+1)) =
      if i.1.val < m*N+1 then (if j = i then 1 else 0) else 0 := by
    simp only [select,Nat.zero_le,true_and,zero_add,tsub_zero,apply_ite (part b j),top_axis,
      map_zero]
  rw [he]
  simp only [apply_ite a,map_zero,map_one]

include hw in
theorem diagonal [CharZero F] (i : Vars b m N D) :
    a (part b i (linear i (system b t w G m N D))) ≠ 0 := by
  rw [entries b t w G m N D a hw i i le_rfl]
  have hi := i.1.isLt
  simp only [width,Nat.succ_mul] at hi
  simp only [Nat.succ_mul]
  split_ifs <;> first | omega | simp only [zero_add,add_zero,mul_one,mul_zero,zero_sub,sub_zero,
      neg_ne_zero,Nat.cast_ne_zero]
  all_goals simp

end Deformation
end
end ConjectureE.Implicit
