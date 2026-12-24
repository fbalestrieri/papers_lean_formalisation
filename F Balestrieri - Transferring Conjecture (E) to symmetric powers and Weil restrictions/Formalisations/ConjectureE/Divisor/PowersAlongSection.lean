import ConjectureE.Divisor.ReducedRationalUnits

/-! # Restriction of divisibility to the generic point of a section -/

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

variable [IsIntegral X] [IsIntegral Y] {s : Y ⟶ X}
    {a : X.functionFieldˣ} {y : Y} {m n : ℕ}

abbrev specialize (s : Y ⟶ X) :
    (X.presheaf.stalk (s (genericPoint Y)))ˣ →* Y.functionFieldˣ :=
  Units.map (s.stalkMap (genericPoint Y)).hom.toMonoidHom

def Along (s : Y ⟶ X) (n : ℕ) (y : Y) (a : X.functionFieldˣ) : Prop :=
  ∃ w, atField _ w = a ∧ Power n y (specialize s w)

theorem power_pow (y : Y) (z : Y.functionFieldˣ) (n : ℕ) : Power n y (z ^ n) :=
  ⟨1,z,by rw [map_one,one_mul]⟩

theorem Along.detect [IsIntegrallyClosed (X.presheaf.stalk (s (genericPoint Y)))]
    {r : X.presheaf.stalk (s y)} (ha : Along s (m+1) y a)
    (hr : Reduced m (s y) a r) :
    ∃ (u : (Y.presheaf.stalk y)ˣ) (z : Y.functionField),
      algebraMap (Y.presheaf.stalk y) Y.functionField (s.stalkMap y r) =
        algebraMap (Y.presheaf.stalk y) Y.functionField u.val * z ^ (m+1) := by
  obtain ⟨w,rfl,hw⟩ := ha
  let η := genericPoint Y
  have h : η ⤳ y := (genericPoint_spec Y).specializes trivial
  let t := h.map s.continuous
  have hu := (hr.spec t).unit (power_of_regular ⟨w,rfl⟩ _)
  let v := hu.unit
  obtain ⟨_,b,hb⟩ := hr
  have he : atField (s η) w = atField (s η) v * b ^ (m+1) := by
    apply Units.ext
    rw [Units.val_mul,Units.val_pow_eq_pow_val,hb,← form_spec t r]
    rfl
  have hb' : b ^ (m+1) ∈ Regular (s η) :=
    ⟨w/v,by rw [map_div,he,mul_div_cancel_left]⟩
  obtain ⟨c,hc⟩ := regular_pow (Nat.succ_pos _) hb'
  have ee : w = v * c ^ (m+1) := unit_inj _ (by rw [map_mul,map_pow,hc,he])
  rw [ee,map_mul,map_pow] at hw
  have hp := hw.div (power_pow y (specialize s c) _)
  rw [mul_div_cancel_right] at hp
  have E : (specialize s v).val = algebraMap (Y.presheaf.stalk y) Y.functionField (s.stalkMap y r) :=
    s.stalkSpecializes_stalkMap_apply _ _ h r
  rw [← E]
  exact hp.coe

end
end ConjectureE.Divisor
