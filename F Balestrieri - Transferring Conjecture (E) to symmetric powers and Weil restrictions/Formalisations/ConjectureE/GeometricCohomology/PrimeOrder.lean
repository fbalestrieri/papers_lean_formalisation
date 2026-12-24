import ConjectureE.GeometricCohomology.KummerPurity

/-! # Orders of rational units at a prime divisor -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.Divisor
open CurveMap Infinitesimal SheafLift UniqueFactorizationMonoid
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} [IsIntegral X] {x y : X}
    {a b : X.functionFieldˣ} {s t : Set X}

variable [UniqueFactorizationMonoid (X.presheaf.stalk x)]

theorem CodimOne.associated (hx : CodimOne x)
    {r p : X.presheaf.stalk x} (hr : Prime r) (hp : Prime p) : Associated r p := by
  apply prime_assoc hr hp
  exact ((hx.2 _ (prime_spec hr)).resolve_left (prime_codim hr).1).trans
    ((hx.2 _ (prime_spec hp)).resolve_left (prime_codim hp).1).symm

theorem CodimOne.factor (hx : CodimOne x) {p : X.presheaf.stalk x} (hp : Prime p)
    (r : X.presheaf.stalk x) (h : r ≠ 0) : ∃ n : ℕ, Associated (p^n) r := by
  induction r using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (h rfl)
  | h₂ r hu => exact ⟨0, hu.unit, by rw [pow_zero, one_mul, hu.unit_spec]⟩
  | h₃ r q hr hq ih =>
    obtain ⟨n, hn⟩ := ih hr
    exact ⟨n+1, by rw [pow_succ']; exact (hx.associated hp hq).mul_mul hn⟩

/-- The order at a height-one point is the exponent of a fixed
rational function, modulo the subgroup of regular units. -/
theorem CodimOne.uniformizer (hx : CodimOne x) :
    ∃ π : X.functionFieldˣ, ∀ b : X.functionFieldˣ, ∃ d : ℤ, b / π ^ d ∈ Regular x := by
  obtain ⟨p, hp⟩ := prime_at hx.1
  let A := X.presheaf.stalk x
  let f := algebraMap A X.functionField
  let π := Units.mk0 (f p) ((map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr hp.ne_zero)
  refine ⟨π, fun b => ?_⟩
  obtain ⟨r, s, hs, e⟩ := IsFractionRing.div_surjective A b.val
  have hr : r ≠ 0 := by
    rintro rfl
    exact b.ne_zero (by simpa using e.symm)
  obtain ⟨n, u, hu⟩ := hx.factor hp r hr
  obtain ⟨m, v, hv⟩ := hx.factor hp s (mem_nonZeroDivisors_iff_ne_zero.mp hs)
  have he : b = (π ^ n * atField x u) / (π ^ m * atField x v) := by
    apply Units.ext
    rw [← e, ← hu, ← hv, map_mul, map_mul, map_pow, map_pow, Units.val_div_eq_div_val]
    rfl
  refine ⟨(n : ℤ) - m, u / v, ?_⟩
  rw [map_div, he, zpow_sub, zpow_natCast, zpow_natCast]
  rw [← div_eq_mul_inv, ← div_mul_div_comm, mul_div_cancel_left]

end
end ConjectureE.Divisor
