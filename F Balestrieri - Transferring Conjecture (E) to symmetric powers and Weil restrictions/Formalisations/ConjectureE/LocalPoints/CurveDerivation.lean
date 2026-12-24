import ConjectureE.LocalPoints.PadicCurve
import Mathlib.RingTheory.Derivation.MapCoeffs

/-! # A derivation tangent to the integral plane model -/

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

section Tangent
variable [Nontrivial R]

theorem relation_dvd (P : ℤ[X][X]) (h : aeval b.gen P = 0) : b.minpolyGen ∣ P := by
  apply (modByMonic_eq_zero_iff_dvd b.minpolyGen_monic).mp
  by_contra hn
  have he := b.dim_le_natDegree_of_root hn ((aeval_modByMonic_eq_self_of_root b.aeval_minpolyGen).trans h)
  have ne : b.minpolyGen ≠ 1 := by
    intro ht
    have H := b.aeval_minpolyGen
    rw [ht,map_one] at H
    exact one_ne_zero H
  have lt := natDegree_modByMonic_lt P b.minpolyGen_monic ne
  rw [b.natDegree_minpolyGen] at lt
  exact lt.not_ge he

/-- Apply the vector field (F_y, -F_x) on the polynomial ring and
descend it to the quotient by the equation F. -/
theorem tangent : ∃ D : Derivation ℤ R R, D (x R) = separant b := by
  letI : Differential ℤ[X] := ⟨derivative'⟩
  let F := b.minpolyGen
  let δ : Derivation ℤ ℤ[X][X] ℤ[X][X] := derivative F • Differential.mapCoeffs -
    Differential.mapCoeffs F • derivative'.restrictScalars ℤ
  have h : δ F = 0 := by
    change derivative F * Differential.mapCoeffs F -
      Differential.mapCoeffs F * derivative F = 0
    rw [mul_comm,sub_self]
  let q := (aeval b.gen : ℤ[X][X] →ₐ[ℤ[X]] R).toRingHom.toIntAlgHom
  have surj : Function.Surjective q := fun a => by
    obtain ⟨P,hP⟩ := b.exists_eq_aeval' a
    exact ⟨P,hP.symm⟩
  have hd : ∀ P, q P = 0 → q (δ P) = 0 := by
    intro P hP
    obtain ⟨G,he⟩ := relation_dvd b P hP
    have hF : q F = 0 := b.aeval_minpolyGen
    change P = F*G at he
    rw [he,δ.leibniz,smul_eq_mul,smul_eq_mul,h,mul_zero,add_zero,map_mul,hF,zero_mul]
  have hx : q (C X) = x R := aeval_C _ _
  refine ⟨Derivation.liftOfSurjective (d := δ) surj hd,?_⟩
  rw [← hx,Derivation.liftOfSurjective_apply]
  have H : δ (C X) = derivative F := by
    simp only [δ,Derivation.coe_sub,Pi.sub_apply,Derivation.coe_smul,Pi.smul_apply,
      Differential.mapCoeffs_C,Derivation.restrictScalars_apply,derivative'_apply,derivative_C,
      smul_eq_mul,mul_zero,sub_zero]
    change derivative F * C (derivative X) = _
    rw [derivative_X,map_one,mul_one]
  rw [H]
  rfl

end Tangent

section Constants
variable {ι : Type} [Fintype ι] [IsDomain R]
    (D : Derivation ℤ R R) {v c : R} {u : ι → R}

theorem derivative_relation (dx : D (x R) ≠ 0) (hv : v ≠ 0)
    (hu : ∀ i, v * D (u i) = c * u i) (P : ι → ℤ[X])
    (hP : ∑ i, base R (P i) * u i = 0) :
    ∑ i, base R (derivative (P i)) * u i = 0 := by
  apply (mul_left_cancel₀ (mul_ne_zero hv dx))
  rw [mul_zero]
  calc
    _ = v * D (∑ i, base R (P i) * u i) - c * ∑ i, base R (P i) * u i := by
      rw [map_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [D.leibniz,smul_eq_mul,smul_eq_mul,derivative_base D (P i)]
      linear_combination -(base R (P i)) * hu i
    _ = 0 := by rw [hP,map_zero,mul_zero,mul_zero,sub_zero]

theorem independent_constants (dx : D (x R) ≠ 0) (hv : v ≠ 0)
    (hu : ∀ i, v * D (u i) = c * u i) (hi : Independent Finset.univ u) :
    LinearIndependent ℤ[X] u := by
  have H (P : ι → ℤ[X]) (h : ∑ i, base R (P i) * u i = 0)
      (hd : ∀ i, (P i).natDegree = 0) : ∀ i, P i = 0 := by
    have hc (i) : P i = ((P i).coeff 0 : ℤ[X]) :=
      (eq_C_of_natDegree_eq_zero (hd i)).trans (map_intCast C _)
    have he : ∑ i, (((P i).coeff 0 : ℤ) : R) * u i = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
      rw [← map_intCast (base R),← hc]
    intro i
    exact (hc i).trans (by rw [hi _ he i (Finset.mem_univ _),Int.cast_zero])
  rw [Fintype.linearIndependent_iff]
  intro P hp
  simp only [Algebra.smul_def] at hp
  obtain ⟨n,hn⟩ := Finite.exists_le fun i => (P i).natDegree
  induction n generalizing P with
  | zero => exact H P hp fun i => Nat.eq_zero_of_le_zero (hn i)
  | succ n ih =>
    have H' := ih _ (derivative_relation D dx hv hu P hp) (fun i =>
      (natDegree_derivative_le _).trans (by have := hn i; omega))
    exact H P hp fun i => natDegree_eq_zero_of_derivative_eq_zero (H' i)

omit [Algebra ℤ[X] R] [IsDomain R] in
theorem power_rule {a t : R} (ha : v * D a = a * t) (n : ℕ) :
    v * D (a^n) = (n:R) * t * a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,D.leibniz,smul_eq_mul,smul_eq_mul,Nat.cast_succ]
    linear_combination a * ih + a^n * ha

variable {L : Type} [Field L] [CharZero L]

include b in
theorem algebraic_constant (f : R →+* L) (hf : Function.Injective f) (dx : D (x R) ≠ 0)
    {a : R} (hv : v ≠ 0) (h : v * D a = a * D v) :
    IsAlgebraic ℚ (f a / f v) := by
  apply IsAlgebraic.extendScalars (R := ℤ) (S := ℚ) (by exact Int.cast_injective)
  let d := b.dim
  let w (i : Fin (d+1)) := a^i.val * v^(d-i.val)
  have he (i : Fin (d+1)) : v * D (w i) = ((d:R) * D v) * w i := by
    have e : (d:R) = (i.val:R) + ((d-i.val:ℕ) : R) := by
      rw [← Nat.cast_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
    dsimp only [w]
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,e]
    linear_combination a^i.val * power_rule D (v := v) (a := v) (t := D v) rfl (d-i.val) +
      v^(d-i.val) * power_rule D h i.val
  have hn : ¬ Independent Finset.univ w := by
    intro hi
    haveI := b.finite
    have le := (independent_constants D dx hv he hi).fintype_card_le_finrank
    rw [Fintype.card_fin,b.finrank] at le
    exact Nat.not_succ_le_self _ le
  unfold Independent at hn
  push Not at hn
  obtain ⟨c,hc,i,_,hi⟩ := hn
  refine ⟨series c,fun eq => hi (by rw [← series_coeff c i,eq,coeff_zero]),?_⟩
  have hv' : f v ≠ 0 := fun h => hv (hf (h.trans (map_zero _).symm))
  apply mul_left_cancel₀ (pow_ne_zero d hv')
  rw [mul_zero,series,map_sum,Finset.mul_sum]
  have e := congrArg f hc
  rw [map_sum,map_zero] at e
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) e
  dsimp only [w]
  rw [map_mul,map_mul,aeval_C,map_pow,aeval_X,map_intCast,map_mul,map_pow,map_pow]
  change f v ^ d * ((c j : L) * (f a / f v) ^ j.val) = _
  rw [div_pow,show f v ^ d = f v ^ j.val * f v ^ (d-j.val) by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]]
  have H := pow_ne_zero j.val hv'
  rw [div_eq_mul_inv]
  calc
    _ = (f v ^ j.val * (f v ^ j.val)⁻¹) * ((c j : L) * (f a^j.val * f v^(d-j.val))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ H,one_mul]

/-- Relative algebraic closedness of the ground field in the given
function field is the only constant-field condition. -/
def GroundConstants (L : Type) [Field L] [CharZero L] : Prop :=
  ∀ a : L, IsAlgebraic ℚ a → ∃ q : ℚ, (q : L) = a

include b in
theorem rational_constants (f : R →+* L) (hf : Function.Injective f) (ground : GroundConstants L)
    (dx : D (x R) ≠ 0) : RationalConstants D := by
  intro a v hv h
  obtain ⟨q,hq⟩ := ground _ (algebraic_constant b D f hf dx hv h)
  have hv' : f v ≠ 0 := fun h => hv (hf (h.trans (map_zero _).symm))
  rw [Rat.cast_def,div_eq_div_iff (by exact_mod_cast q.den_ne_zero) hv'] at hq
  refine ⟨q.num,q.den,by exact_mod_cast q.den_ne_zero,hf ?_⟩
  rw [map_mul,map_mul,map_intCast,map_intCast,Int.cast_natCast,mul_comm]
  exact hq.symm

include b in
theorem local_points (f : R →+* L) (hf : Function.Injective f) (ground : GroundConstants L)
    {w : R} (hw : w ≠ 0) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime], ∃ g : R →+* ℚ_[l], g w ≠ 0 := by
  obtain ⟨D,hD⟩ := tangent b
  have dx := hD.trans_ne (separant_ne b)
  exact points_padic b (rational_constants b D f hf ground dx) dx hw

end Constants

end Plane
end
end ConjectureE.LocalPoints
