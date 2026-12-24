import ConjectureE.Ultra.PlaneTangent
import ConjectureE.LocalPoints.DifferentialVanishing

/-! # Derivatives on the product of two curves -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
open scoped TensorProduct
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]

variable (D : Derivation F R R)

/-- Differentiate only in the first factor of the square of a curve. -/
def firstD : Derivation ℤ (R ⊗[F] R) (R ⊗[F] R) := by
  let L := D.toLinearMap.rTensor R
  have H (a b : R) : L (a ⊗ₜ[F] b) = D a ⊗ₜ[F] b := LinearMap.rTensor_tmul ..
  refine (Derivation.mk' L ?_).restrictScalars ℤ
  intro u v
  simp only [smul_eq_mul]
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add]; ring
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => rw [mul_add,map_add,hc,hd,map_add]; ring
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,H,D.leibniz,smul_eq_mul,smul_eq_mul,
        TensorProduct.add_tmul,H,H,Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul,mul_comm d b]

theorem firstD_tmul (a b : R) : firstD D (a ⊗ₜ[F] b) = D a ⊗ₜ[F] b :=
  LinearMap.rTensor_tmul R D.toLinearMap b a

theorem iter_tmul (a b : R) (n : ℕ) :
    (firstD D)^[n] (a ⊗ₜ[F] b) = D^[n] a ⊗ₜ[F] b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,firstD_tmul,Function.iterate_succ_apply']

open LocalPoints
variable (K : Type) [Field K] [CharZero K] {S : Type} [CommRing S] [Algebra K S]
    (δ : Derivation ℤ S S) {g z w : S}

include K in
theorem lift_order {n : ℕ} (h : g^n ∣ z) (hj : δ^[n] z ∈ Ideal.span {g}) :
    g^(n+1) ∣ δ g ^ n * z := by
  let I := Ideal.span {g}
  let π := Ideal.Quotient.mk I
  obtain ⟨b,rfl⟩ := h
  have he := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr hj
  rw [iter_leading δ I g (Ideal.subset_span (by simp)),mul_assoc] at he
  have hunit : IsUnit (n.factorial : S ⧸ I) := by
    simpa only [map_natCast] using IsUnit.map (π.comp (algebraMap K S))
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero) : IsUnit (n.factorial : K))
  have hd : g ∣ δ g ^ n * b := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    rw [map_mul,map_pow]
    exact hunit.mul_right_eq_zero.mp he
  rw [pow_succ,mul_left_comm]
  exact mul_dvd_mul_left _ hd

include K in
theorem order_of_derivatives {m : ℕ} (h : ∀ i < m, δ^[i] z ∈ Ideal.span {g}) :
    g^m ∣ (δ g)^(loss m) * z := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [loss,pow_add (δ g),mul_assoc]
    exact lift_order K δ (ih fun i hi => h i (by omega))
      (iter_mul_mem δ _ _ _ z fun i hi => h i (by omega))

include K in
theorem order_with_weight {m : ℕ} (h : ∀ i < m, w * δ^[i] z ∈ Ideal.span {g}) :
    g^m ∣ (δ g)^(loss m) * (w^m * z) :=
  order_of_derivatives K δ fun _ hi =>
    iter_weight δ _ _ _ _ _ hi fun j hj => h j (hj.trans_lt hi)

end Plane
end
end ConjectureE.Ultra
