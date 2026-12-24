import ConjectureE.LocalPoints.IntegralPlane

/-! # Degree bounds in the power basis of an integral plane curve -/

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

variable {ι : Type} {a c : R} {n m : ℕ}

def Bound (n : ℕ) (a : R) : Prop := ∀ i, (coef b i a).natDegree ≤ n

theorem finite_bound {ι : Type} [Finite ι] (v : ι → R) :
    ∃ n, ∀ i, Bound b n (v i) := by
  obtain ⟨n,h⟩ := Finite.exists_le fun u : ι × Fin b.dim => (coef b u.2 (v u.1)).natDegree
  exact ⟨n,fun i j => h (i,j)⟩

theorem bounded (a : R) : ∃ n, Bound b n a := by
  obtain ⟨n,h⟩ := Finite.exists_le fun i => (coef b i a).natDegree
  exact ⟨n,h⟩

theorem bound_basis (i : Fin b.dim) : Bound b 0 (b.basis i) := by
  intro j
  rw [coef_basis]
  split <;> simp

theorem bound_one [Nontrivial R] : Bound b 0 1 := by
  have H := bound_basis b ⟨0,b.dim_pos⟩
  rwa [b.basis_eq_pow,Fin.val_mk,pow_zero] at H

variable {b}

theorem Bound.mono (h : Bound b n a) (hn : n ≤ m) : Bound b m a :=
  fun i => (h i).trans hn

theorem Bound.add (h : Bound b n a) (k : Bound b n c) : Bound b n (a+c) := by
  intro i
  rw [map_add]
  exact (natDegree_add_le _ _).trans (max_le (h _) (k _))

theorem Bound.sub (h : Bound b n a) (k : Bound b n c) : Bound b n (a-c) := by
  intro i
  rw [map_sub]
  exact (natDegree_sub_le _ _).trans (max_le (h _) (k _))

theorem Bound.sum (s : Finset ι) (v : ι → R) (h : ∀ i ∈ s, Bound b n (v i)) :
    Bound b n (∑ i ∈ s, v i) := by
  intro j
  rw [map_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi j

theorem Bound.mul_base (h : Bound b n a) {P : ℤ[X]} (hp : P.natDegree ≤ m) :
    Bound b (m+n) (base R P * a) := by
  intro i
  rw [coef_mul_base]
  exact natDegree_mul_le.trans (Nat.add_le_add hp (h i))

theorem Bound.mul_x (h : Bound b n a) (m : ℕ) : Bound b (m+n) (x R^m * a) := by
  rw [x,← map_pow]
  exact h.mul_base (by simp)

variable (b)

theorem mul_cost : ∃ C : ℕ, ∀ {a c : R} {n m : ℕ}, Bound b n a → Bound b m c →
    Bound b (n+m+C) (a*c) := by
  obtain ⟨C,h⟩ := finite_bound b (fun t : Fin b.dim × Fin b.dim => b.basis t.1 * b.basis t.2)
  refine ⟨C,?_⟩
  intro a c n m ha hc
  rw [← expand b a,← expand b c,Finset.sum_mul_sum]
  refine Bound.sum _ _ fun i _ => Bound.sum _ _ fun j _ => ?_
  rw [mul_mul_mul_comm,← map_mul]
  exact (h (i,j)).mul_base (natDegree_mul_le.trans (Nat.add_le_add (ha _) (hc _)))

theorem derivative_base (D : Derivation ℤ R R) (P : ℤ[X]) :
    D (base R P) = base R (derivative P) * D (x R) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,derivative_C_mul_X_pow]
    have hC (c : ℤ) : C c = (c:ℤ[X]) := map_intCast C c
    simp only [hC,map_pow,map_mul,map_natCast,Int.cast_mul,Int.cast_natCast,map_intCast,D.leibniz,D.map_intCast,
      D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,x]
    ring

theorem derivative_cost (D : Derivation ℤ R R) :
    ∃ C : ℕ, ∀ {a : R} {n : ℕ}, Bound b n a → Bound b (n+C) (D a) := by
  obtain ⟨C,h⟩ := finite_bound b (fun i => D (b.basis i))
  obtain ⟨M,hm⟩ := finite_bound b (fun i => D (x R) * b.basis i)
  refine ⟨max C M,?_⟩
  intro a n ha
  rw [← expand b a,map_sum]
  apply Bound.sum
  intro i _
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,derivative_base,mul_comm (b.basis i),mul_assoc]
  exact ((h i).mono (le_max_left _ _ ) |>.mul_base (ha i)).add
    (((hm i).mono (le_max_right _ _)).mul_base
      ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (ha i))))

variable {b}

theorem Bound.pow [Nontrivial R] {C : ℕ}
    (mul : ∀ {a c : R} {n m : ℕ}, Bound b n a → Bound b m c → Bound b (n+m+C) (a*c))
    (h : Bound b n a) (l : ℕ) : Bound b (l * (n+C)) (a^l) := by
  induction l with
  | zero => rw [pow_zero,zero_mul]; exact bound_one b
  | succ l ih =>
    rw [pow_succ,Nat.succ_mul,← add_assoc]
    exact mul ih h

theorem Bound.iter {C : ℕ} {D : Derivation ℤ R R}
    (der : ∀ {a : R} {n : ℕ}, Bound b n a → Bound b (n+C) (D a))
    (h : Bound b n a) (l : ℕ) : Bound b (n+l*C) (D^[l] a) := by
  induction l with
  | zero => simpa
  | succ l ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← add_assoc]
    exact der ih

end Plane
end
end ConjectureE.LocalPoints
