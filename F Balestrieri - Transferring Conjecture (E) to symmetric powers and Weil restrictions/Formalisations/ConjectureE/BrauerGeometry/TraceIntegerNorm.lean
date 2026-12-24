import ConjectureE.BrauerGeometry.TraceTraits

/-! # Reduction of a norm equation at the inertia valuation -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

theorem integer_norm [IsDomain R] [ValuationRing R] [Algebra R E] [IsFractionRing R E]
    {σ : R →+* R} {τ : E →+* E} (h : ∀ a, algebraMap R E (σ a) = τ (algebraMap R E a))
    (x : Eˣ) (y : Rˣ) (he : x.val * τ x.val = algebraMap R E y.val) :
    ∃ r : Rˣ, algebraMap R E r.val = x.val := by
  let i := algebraMap R E
  have inside (u : Eˣ) (w : Rˣ) (hw : u.val * τ u.val = i w.val)
      (a : R) (ha : i a = u.val) : ∃ r : Rˣ, i r.val = u.val := by
    have H : a * σ a = w.val := by
      apply IsFractionRing.injective R E
      rw [map_mul,h,ha,hw]
    have hu : IsUnit a := isUnit_of_mul_isUnit_left (show IsUnit (a * σ a) by rw [H]; exact w.isUnit)
    exact ⟨hu.unit,(congrArg i hu.unit_spec).trans ha⟩
  rcases ValuationRing.isInteger_or_isInteger R x.val with ⟨a,ha⟩ | ⟨a,ha⟩
  · exact inside x y he a ha
  have he' : (x⁻¹).val * τ (x⁻¹).val = i (y⁻¹).val := by
    apply mul_right_cancel₀ (y.isUnit.map i).ne_zero
    rw [← map_mul,Units.inv_mul,map_one,← he,mul_mul_mul_comm,← map_mul,
      Units.inv_mul,map_one,mul_one]
  obtain ⟨r,hr⟩ := inside x⁻¹ y⁻¹ he' a (by rw [Units.val_inv_eq_inv_val]; exact ha)
  refine ⟨r⁻¹,?_⟩
  apply mul_right_cancel₀ (x⁻¹).ne_zero
  rw [Units.mul_inv,← hr,← map_mul,Units.inv_mul,map_one]

end
end ConjectureE.BrauerGeometry.Trace
