import ConjectureE.Divisor.DetectingPrimes
import ConjectureE.Divisor.SpecializedEquations

/-! # Rational units modulo local units and powers -/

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

variable [IsIntegral X] {x y : X} {a b : X.functionFieldˣ} {m n : ℕ}

abbrev atField (x : X) : (X.presheaf.stalk x)ˣ →* X.functionFieldˣ :=
  Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom

def Regular (x : X) : Subgroup X.functionFieldˣ := (atField x).range

theorem unit_inj (x : X) : Function.Injective (atField x) :=
  Units.map_injective (IsFractionRing.injective _ _)

theorem regular_spec (h : y ⤳ x) (ha : a ∈ Regular x) : a ∈ Regular y := by
  obtain ⟨u,rfl⟩ := ha
  exact ⟨Units.map (X.presheaf.stalkSpecializes h).hom.toMonoidHom u,
    Units.ext (form_spec h u.val)⟩

def Power (n : ℕ) (x : X) (a : X.functionFieldˣ) : Prop :=
  ∃ (u : (X.presheaf.stalk x)ˣ) (z : X.functionFieldˣ), a = atField x u * z ^ n

theorem power_of_regular (ha : a ∈ Regular x) (n : ℕ) : Power n x a := by
  obtain ⟨u,rfl⟩ := ha
  exact ⟨u,1,by rw [one_pow,mul_one]⟩

theorem Power.mul (ha : Power n x a) (hb : Power n x b) : Power n x (a*b) := by
  obtain ⟨u,v,rfl⟩ := ha
  obtain ⟨w,z,rfl⟩ := hb
  exact ⟨u*w,v*z,by rw [map_mul,mul_pow,mul_mul_mul_comm]⟩

theorem Power.div (ha : Power n x a) (hb : Power n x b) : Power n x (a/b) := by
  obtain ⟨u,v,rfl⟩ := ha
  obtain ⟨w,z,rfl⟩ := hb
  exact ⟨u/w,v/z,by rw [map_div,div_pow,div_mul_div_comm]⟩

theorem Power.spec (h : y ⤳ x) (ha : Power n x a) : Power n y a := by
  obtain ⟨u,z,rfl⟩ := ha
  obtain ⟨v,hv⟩ := regular_spec h (show atField x u ∈ Regular x from ⟨u,rfl⟩)
  exact ⟨v,z,by rw [hv]⟩

theorem regular_pow [IsIntegrallyClosed (X.presheaf.stalk x)]
    (hn : 0 < n) (h : a ^ n ∈ Regular x) : a ∈ Regular x := by
  let i := algebraMap (X.presheaf.stalk x) X.functionField
  have H (b : X.functionFieldˣ) (hb : b ^ n ∈ Regular x) : ∃ t, i t = b.val := by
    obtain ⟨u,hu⟩ := hb
    have e : b.val ^ n = i u.val :=
      (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val hu.symm)
    exact IsIntegrallyClosed.algebraMap_eq_of_integral
      (_root_.IsIntegral.of_pow hn (by rw [e]; exact isIntegral_algebraMap))
  obtain ⟨u,hu⟩ := H a h
  obtain ⟨v,hv⟩ := H a⁻¹ (by rw [inv_pow]; exact (Regular x).inv_mem h)
  have e : u*v = 1 := IsFractionRing.injective _ X.functionField
    (by change i (u*v) = i 1; rw [map_mul,hu,hv,Units.mul_inv,map_one])
  exact ⟨⟨u,v,e,(mul_comm ..).trans e⟩,Units.ext hu⟩

theorem Power.coe (h : Power n x a) :
    ∃ (u : (X.presheaf.stalk x)ˣ) (z : X.functionField),
      a.val = algebraMap (X.presheaf.stalk x) X.functionField u.val * z ^ n := by
  obtain ⟨u,z,rfl⟩ := h
  exact ⟨u,z.val,by rw [Units.val_mul,Units.val_pow_eq_pow_val]; rfl⟩

end
end ConjectureE.Divisor
