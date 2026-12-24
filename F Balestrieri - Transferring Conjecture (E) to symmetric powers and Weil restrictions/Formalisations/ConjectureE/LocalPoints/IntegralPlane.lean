import ConjectureE.LocalPoints.DifferentialIndependence

/-! # Integral plane curves finite over the affine line -/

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

abbrev base (R : Type) [CommRing R] [Algebra ℤ[X] R] := algebraMap ℤ[X] R
abbrev x (R : Type) [CommRing R] [Algebra ℤ[X] R] := base R X
abbrev coef (i : Fin b.dim) := b.basis.coord i

theorem expand (a : R) : ∑ i, base R (coef b i a) * b.basis i = a := by
  simp only [base,coef,Module.Basis.coord_apply,← Algebra.smul_def,b.basis.sum_repr]

theorem determines : Determines (x R) b.gen := by
  intro T _ f g hx hy
  have he : f.comp (base R) = g.comp (base R) := by
    refine Polynomial.ringHom_ext (fun a => ?_) hx
    rw [show (C a : ℤ[X]) = (a : ℤ[X]) from map_intCast C a,map_intCast,map_intCast]
  ext a
  rw [← expand b a,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,show f (base R _) = g (base R (coef b i a)) from
    DFunLike.congr_fun he _,b.coe_basis,map_pow,map_pow,hy]

theorem coef_basis (i j : Fin b.dim) :
    coef b i (b.basis j) = if j = i then 1 else 0 := by
  rw [coef,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]

theorem coef_mul_base (i : Fin b.dim) (P : ℤ[X]) (a : R) :
    coef b i (base R P * a) = P * coef b i a := by
  rw [base,← Algebra.smul_def,map_smul,smul_eq_mul]

theorem coef_mul_nat (i : Fin b.dim) (n : ℕ) (a : R) :
    coef b i ((n:R) * a) = (n:ℤ[X]) * coef b i a := by
  simpa only [map_natCast] using coef_mul_base b i n a

theorem reduce_nonzero {P : ℤ[X]} (hP : P ≠ 0) :
    ∀ᶠ p : ℕ in atTop, P.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  filter_upwards [eventually_gt_atTop P.leadingCoeff.natAbs] with p hp h
  have H := congrArg (fun Q : (ZMod p)[X] => Q.coeff P.natDegree) h
  dsimp only at H
  rw [coeff_map,coeff_natDegree,coeff_zero,Int.coe_castRingHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at H
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hP)) hp H

variable [IsDomain R]

abbrev firstIndex : Fin b.dim := ⟨0,b.dim_pos⟩

theorem coef_base (P : ℤ[X]) : coef b (firstIndex b) (base R P) = P := by
  have he : b.basis (firstIndex b) = 1 := by rw [b.coe_basis]; exact pow_zero _
  rw [← mul_one (base R P),← he,coef_mul_base,coef_basis,if_pos rfl,mul_one]

include b in
theorem divides_base {a : R} (ha : a ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ a ∣ base R P := by
  haveI := b.finite
  exact (Algebra.IsIntegral.isIntegral (R := ℤ[X]) a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha)

include b in
theorem survives : Survives R := by
  intro a c ha hc
  obtain ⟨P,hP,hpa⟩ := divides_base b ha
  obtain ⟨Q,hQ,hqc⟩ := divides_base b hc
  filter_upwards [reduce_nonzero hP,reduce_nonzero hQ] with p hp hq hprime hz
  haveI : Fact p.Prime := ⟨hprime⟩
  have h : (p:R) ∣ base R (P*Q^p) := by
    rw [map_mul,map_pow]
    exact hz.trans (mul_dvd_mul hpa (pow_dvd_pow_of_dvd hqc _))
  obtain ⟨a',he⟩ := h
  have ht := congrArg (coef b (firstIndex b)) he
  rw [coef_base,coef_mul_nat] at ht
  apply mul_ne_zero hp (pow_ne_zero p hq)
  rw [← Polynomial.map_pow,← Polynomial.map_mul,ht,Polynomial.map_mul,
    Polynomial.map_natCast,CharP.cast_eq_zero,zero_mul]

theorem reduce_dvd (P : ℤ[X]) :
    P.map (Int.castRingHom (ZMod p)) = 0 ↔ (p:ℤ[X]) ∣ P := by
  rw [← map_natCast (C : ℤ →+* ℤ[X]),C_dvd_iff_dvd_coeff]
  simp only [Polynomial.ext_iff,coeff_map,Int.coe_castRingHom,coeff_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem low_degree_polynomial (hp : Nat.Prime p) {m : ℕ} {P : ℤ[X]}
    (hdeg : P.natDegree < m*p) (he : P ∈ Ideal.span {(p:ℤ[X]),(X^p-X)^m}) :
    (p:ℤ[X]) ∣ P := by
  haveI : Fact p.Prime := ⟨hp⟩
  apply (reduce_dvd P).mp
  by_contra hn
  have h : (X^p-X : (ZMod p)[X])^m ∣ P.map (Int.castRingHom (ZMod p)) := by
    obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp he
    rw [← e,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_natCast,
      CharP.cast_eq_zero,mul_zero,zero_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X]
    exact dvd_mul_left _ _
  have bad := (natDegree_le_of_dvd h hn).trans natDegree_map_le
  rw [natDegree_pow,FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt] at bad
  exact hdeg.not_ge bad

omit [IsDomain R] in
/-- A nonzero function of degree below mp cannot vanish to order m
over every rational value of the parameter. -/
theorem low_degree (hp : Nat.Prime p) {m : ℕ} {z : R}
    (deg : ∀ i, (coef b i z).natDegree < m*p)
    (h : z ∈ Ideal.span {(p:R),(x R^p-x R)^m}) : (p:R) ∣ z := by
  have hc (i : Fin b.dim) : (p : ℤ[X]) ∣ coef b i z := by
    apply low_degree_polynomial hp (deg i)
    obtain ⟨a,c,he⟩ := Ideal.mem_span_pair.mp h
    have H := congrArg (coef b i) he
    rw [mul_comm a,mul_comm c,show (x R^p-x R)^m = base R ((X^p-X)^m) by
      rw [map_pow,map_sub,map_pow],map_add,coef_mul_nat,coef_mul_base] at H
    exact Ideal.mem_span_pair.mpr ⟨coef b i a,coef b i c,by
      rw [mul_comm _ (p:ℤ[X]),mul_comm _ ((X^p-X)^m)]
      exact H⟩
  rw [← expand b z]
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_left (by simpa only [map_natCast] using map_dvd (base R) (hc i)) _

end Plane
end
end ConjectureE.LocalPoints
