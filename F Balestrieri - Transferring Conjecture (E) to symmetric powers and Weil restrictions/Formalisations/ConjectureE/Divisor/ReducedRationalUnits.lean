import ConjectureE.Divisor.RationalPowers

/-! # Local reduction of rational units modulo powers -/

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

variable {X Y S T : Scheme.{0}}

variable [IsIntegral X] {x y : X} {a b : X.functionFieldˣ} {m : ℕ}

def Reduced (m : ℕ) (x : X) (a : X.functionFieldˣ) (r : X.presheaf.stalk x) : Prop :=
  PowerFree.Bounded m r ∧ ∃ b : X.functionFieldˣ,
    a.val = algebraMap (X.presheaf.stalk x) X.functionField r * b.val ^ (m+1)

theorem reduce (m : ℕ) (x : X) [UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (a : X.functionFieldˣ) :
    ∃ r : X.presheaf.stalk x, Reduced m x a r := by
  let i := algebraMap (X.presheaf.stalk x) X.functionField
  obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective (X.presheaf.stalk x) a.val
  have hv0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
  have hu : u ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_div] at he
    exact a.ne_zero he.symm
  have hn := mul_ne_zero hu (pow_ne_zero m hv0)
  obtain ⟨q,r,hq,hr⟩ := PowerFree.remove m hn
  have h0 : q ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero _),zero_mul] at hq
    exact hn hq
  have hi := IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  have hd : i v ≠ 0 := (map_ne_zero_iff i hi).mpr hv0
  refine ⟨r,hr,Units.mk0 (i q / i v) (div_ne_zero ((map_ne_zero_iff i hi).mpr h0) hd),?_⟩
  have he' : i u / i v = a.val := he
  rw [← he',Units.val_mk0,div_pow,← mul_div_assoc,div_eq_div_iff hd (pow_ne_zero _ hd)]
  change i u * i v ^ (m+1) = i r * i q ^ (m+1) * i v
  rw [pow_succ (i v),← mul_assoc,← map_pow,← map_mul,hq,map_mul,map_pow,mul_comm _ (i r)]

theorem Reduced.spec (h : y ⤳ x) {r : X.presheaf.stalk x} (hr : Reduced m x a r) :
    Reduced m y a (X.presheaf.stalkSpecializes h r) := by
  obtain ⟨h0,w,hw⟩ := hr
  exact ⟨bounded_spec h h0,w,by rw [form_spec,hw]⟩

theorem Reduced.of_unit {r : X.presheaf.stalk x} (hr : Reduced m x a r)
    (hu : IsUnit r) : Power (m+1) x a := by
  obtain ⟨_,w,hw⟩ := hr
  exact ⟨hu.unit,w,Units.ext (by rw [Units.val_mul,Units.val_pow_eq_pow_val,hw]; rfl)⟩

theorem Reduced.unit [IsIntegrallyClosed (X.presheaf.stalk x)] {r : X.presheaf.stalk x}
    (hr : Reduced m x a r) (ha : Power (m+1) x a) : IsUnit r := by
  obtain ⟨hb,w,hw⟩ := hr
  obtain ⟨u,z,hz⟩ := ha
  have h1 : PowerFree.Bounded m (1 : X.presheaf.stalk x) :=
    ⟨1,one_ne_zero,fun _ _ _ => one_dvd _,one_dvd _⟩
  let i := algebraMap (X.presheaf.stalk x) X.functionField
  have he : i r * (w/z).val ^ (m+1) = i 1 * i u.val := by
    rw [Units.val_div_eq_div_val,div_pow,← mul_div_assoc,← show a.val = i r * w.val ^ (m+1) from hw,
      hz,Units.val_mul,Units.val_pow_eq_pow_val,mul_div_cancel_right₀ _ (pow_ne_zero _ z.ne_zero),
      map_one,one_mul]
    rfl
  obtain ⟨v,hv⟩ := hb.unit h1 _ _ he
  rw [map_one,one_mul,← hv,← map_pow,← map_mul] at he
  exact (IsUnit.mul_iff.mp ((IsFractionRing.injective _ _ he).symm ▸ u.isUnit
    : IsUnit (r * v.val ^ (m+1)))).1

end
end ConjectureE.Divisor
