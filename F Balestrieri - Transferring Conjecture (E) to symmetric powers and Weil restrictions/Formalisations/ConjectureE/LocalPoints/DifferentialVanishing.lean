import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-! # Multiplicity from derivatives modulo a prime -/

namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] {p : ℕ}

section Iteration
variable (D : Derivation ℤ R R)

theorem iter_add (n : ℕ) (u v : R) : D^[n] (u+v) = D^[n] u + D^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]

theorem iter_constant (n : ℕ) (u v : R) (hu : D u = 0) : D^[n] (u*v) = u * D^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Derivation.leibniz,hu,smul_zero,add_zero,
      smul_eq_mul,Function.iterate_succ_apply']

theorem iter_mul_mem (I : Ideal R) (n : ℕ) (u v : R)
    (h : ∀ i ≤ n, D^[i] v ∈ I) : D^[n] (u*v) ∈ I := by
  induction n generalizing u v with
  | zero => exact I.mul_mem_left u (h 0 le_rfl)
  | succ n ih =>
    rw [Function.iterate_succ_apply,D.leibniz,smul_eq_mul,smul_eq_mul,iter_add,
      mul_comm v]
    refine I.add_mem (ih u (D v) fun i hi => ?_) (ih (D u) v fun i hi => h i (by omega))
    exact (Function.iterate_succ_apply D i v) ▸ h (i+1) (by omega)

theorem iter_weight (I : Ideal R) (n m : ℕ) (u v : R) (hm : n < m)
    (h : ∀ i ≤ n, u * D^[i] v ∈ I) : D^[n] (u^m * v) ∈ I := by
  induction n using Nat.strong_induction_on generalizing m v with
  | h n ih => cases n with
  | zero =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ, mul_assoc]
    exact I.mul_mem_left _ (h 0 le_rfl)
  | succ n =>
    rw [Function.iterate_succ_apply,D.leibniz,smul_eq_mul,smul_eq_mul,iter_add,
      D.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
    refine I.add_mem (ih n (by omega) m (D v) (by omega) fun i hi => ?_) ?_
    · rw [← Function.iterate_succ_apply]
      exact h (i+1) (by omega)
    rw [show v * (m * (u^(m-1) * D u)) = (m * D u) * (u^(m-1)*v) by ring]
    apply iter_mul_mem
    intro i hi
    exact ih i (by omega) (m-1) v (by omega) fun l hl => h l (by omega)

theorem iter_leading (I : Ideal R) (g : R) (hg : g ∈ I) (n : ℕ) (b : R) :
    Ideal.Quotient.mk I (D^[n] (g^n*b)) =
      (n.factorial : R ⧸ I) * Ideal.Quotient.mk I (D g)^n * Ideal.Quotient.mk I b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    have e : D (g^(n+1)*b) = g^n * (g * D b + (n+1:R) * D g * b) := by
      rw [D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
        Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
      ring
    rw [Function.iterate_succ_apply,e,ih,map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hg,
      zero_mul,zero_add,Nat.factorial_succ]
    simp only [map_mul,map_add,map_one,map_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

end Iteration

theorem unit_small (S : Type) [CommRing S] (hp : Nat.Prime p) (hz : (p : S) = 0)
    {n : ℕ} (hn : 0 < n) (hlt : n < p) : IsUnit (n : S) := by
  have H := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn hlt)).isCoprime
  have e := H.map (Int.castRingHom S)
  simp only [map_natCast,hz] at e
  exact e.symm.isUnit_of_dvd (dvd_zero _)

/-- Increasing the order along g by one only costs a power of
the derivative, even when the ring modulo p has zero divisors. -/
theorem raise_order (D : Derivation ℤ R R) (hp : Nat.Prime p) {g w z : R} {n : ℕ}
    (hn : n.factorial < p) (hw : w ∈ Ideal.span {(p : R),D g})
    (hz : z ∈ Ideal.span {(p : R),g^n})
    (hd : D^[n] z ∈ Ideal.span {(p : R),g}) :
    w^n * z ∈ Ideal.span {(p : R),g^(n+1)} := by
  let I : Ideal R := Ideal.span {(p:R),g}
  let π := Ideal.Quotient.mk I
  have gp : π (p:R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hg : g ∈ I := Ideal.subset_span (by simp)
  have ep : (p : R ⧸ I) = 0 := (map_natCast π p).symm.trans gp
  obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hz
  have e := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr hd
  rw [mul_comm a,mul_comm b,iter_add,iter_constant D _ _ _ (D.map_natCast p),map_add,
    map_mul,gp,zero_mul,zero_add,iter_leading D I g hg, mul_assoc] at e
  obtain ⟨q,hq⟩ := (unit_small _ hp ep (Nat.factorial_pos n) hn).exists_left_inv
  have he : π (D g)^n * π b = 0 := by
    rw [← one_mul (π (D g)^n * π b),← hq,mul_assoc,e,mul_zero]
  have hw' : w^n * b ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    obtain ⟨r,s,hs⟩ := Ideal.mem_span_pair.mp hw
    rw [← hs,map_mul,map_pow,map_add,map_mul,gp,mul_zero,zero_add,map_mul,mul_pow,
      mul_assoc,he,mul_zero]
  obtain ⟨t,u,hu⟩ := Ideal.mem_span_pair.mp hw'
  apply Ideal.mem_span_pair.mpr
  refine ⟨w^n*a + t*g^n,u,?_⟩
  rw [pow_succ]
  linear_combination g^n * hu

/-- Uniform power of the polynomial used to exclude the bad fibres. -/
def loss : ℕ → ℕ
  | 0 => 0
  | n+1 => n + loss n

theorem order_of_jets (D : Derivation ℤ R R) (hp : Nat.Prime p) {g w z : R} {m : ℕ}
    (hm : m.factorial < p) (hw : w ∈ Ideal.span {(p : R),D g})
    (hz : ∀ i < m, D^[i] z ∈ Ideal.span {(p : R),g}) :
    w^(loss m) * z ∈ Ideal.span {(p : R),g^m} := by
  induction m with
  | zero =>
    exact Ideal.mem_span_pair.mpr ⟨0,z,by simp [loss]⟩
  | succ n ih =>
    have hn := lt_of_le_of_lt (Nat.factorial_le (Nat.le_succ n)) hm
    rw [loss,pow_add w,mul_assoc]
    exact raise_order D hp hn hw (ih hn fun i hi => hz i (by omega))
      (iter_mul_mem D _ n _ z fun i hi => hz i (by omega))

theorem order_of_weighted_jets (D : Derivation ℤ R R) (hp : Nat.Prime p) {g w z : R} {m : ℕ}
    (hm : m.factorial < p) (hw : w ∈ Ideal.span {(p : R),D g})
    (hz : ∀ i < m, w * D^[i] z ∈ Ideal.span {(p : R),g}) :
    w^(loss m + m) * z ∈ Ideal.span {(p : R),g^m} := by
  rw [pow_add,mul_assoc]
  exact order_of_jets D hp hm hw fun i hi => iter_weight D _ _ m _ _ hi fun j hj =>
    hz _ (hj.trans_lt hi)

end
end ConjectureE.LocalPoints
