import ConjectureE.ComparisonTheory.TraceKummer

/-! # Local regularity from divisibility by every positive integer -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory.Division
open Hypersurface Infinitesimal ProjectiveSpace SheafLift
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.AffineCover
open PrincipalOrders ChowFiniteOrder Pic.Frame Divisor
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A]
    {k E F : Type} [Field k] [Field E] [Field F] {m n r : ℕ}
local notation "pt" K:arg => Spec (CommRingCat.of K)

open UniqueFactorizationMonoid
open scoped nonZeroDivisors

theorem divides_power [IsDomain R] [UniqueFactorizationMonoid R] {a b : R} (ha : a ≠ 0)
    (h : ∀ p : R, Prime p → p ∣ a → p ∣ b) : ∃ n : ℕ, a ∣ b ^ n := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ha rfl).elim
  | h₂ a hu => exact ⟨0,hu.dvd⟩
  | h₃ a p _ hp ih =>
    obtain ⟨n,hn⟩ := ih (right_ne_zero_of_mul ha)
      (fun q hq hd => h q hq (dvd_mul_of_dvd_right hd _))
    exact ⟨n+1,by rw [pow_succ'];exact mul_dvd_mul (h p hp (dvd_mul_right _ _)) hn⟩

theorem bounded_element [IsDomain R] [UniqueFactorizationMonoid R] {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ n : ℕ, PowerFree.Bounded n a ∧ PowerFree.Bounded n b := by
  letI : NormalizationMonoid R := UniqueFactorizationMonoid.normalizationMonoid
  let d := radical (a*b)
  have he := mul_ne_zero ha hb
  obtain ⟨n,h⟩ := divides_power (b := d) he
    (fun p hp => (dvd_radical_iff_of_irreducible hp.irreducible he).mpr)
  exact ⟨n,⟨d,radical_ne_zero,isRadical_radical,(dvd_mul_right _ _).trans h⟩,
    ⟨d,radical_ne_zero,isRadical_radical,(dvd_mul_left _ _).trans h⟩⟩

theorem regular_of_powers [IsIntegral X] (x : X)
    [UniqueFactorizationMonoid (X.presheaf.stalk x)] {a : X.functionFieldˣ}
    (h : ∀ n : ℕ, 0 < n → Power n x a) : a ∈ Regular x := by
  let R := X.presheaf.stalk x
  let i := algebraMap R X.functionField
  obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective R a.val
  have hv0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
  have hu : u ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_div] at he
    exact a.ne_zero he.symm
  obtain ⟨n,h₀,h₁⟩ := bounded_element hu hv0
  obtain ⟨t,z,hz⟩ := h (n+1) (Nat.succ_pos _)
  have hd : i v ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
  have ew : i v * z.val ^ (n+1) = i u * i (t⁻¹).val := by
    rw [hz,Units.val_mul,Units.val_pow_eq_pow_val] at he
    have H := (div_eq_iff hd).mp he
    rw [H,mul_right_comm,show (atField x t).val = i t.val from rfl,
      mul_right_comm (i t.val),← map_mul,Units.mul_inv,map_one,one_mul,mul_comm]
  obtain ⟨b,hb⟩ := h₁.unit h₀ z (t⁻¹) ew
  refine ⟨t * b ^ (n+1),?_⟩
  rw [map_mul,map_pow,hz,show Divisor.atField x b = z from Units.ext hb]

end
end ConjectureE.DivisionTheory.Division
