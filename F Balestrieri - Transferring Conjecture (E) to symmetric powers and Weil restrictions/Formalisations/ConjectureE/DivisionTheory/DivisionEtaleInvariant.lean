import ConjectureE.DivisionTheory.DivisionEtaleOrbit
import ConjectureE.DivisionTheory.DivisionEtaleDenominator
import Mathlib.RingTheory.Henselian

/-! # Descent of the orbit polynomial to a normal base -/

namespace ConjectureE.DivisionTheory.Division
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open scoped nonZeroDivisors TensorProduct KaehlerDifferential
open IsLocalRing
variable {k K L : Type} [Field k] [Field K] [Field L]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

variable [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L]
local notation "S₀" => integralClosure R L

variable [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R K] [IsGalois K L]

omit [IsDomain R] in
theorem descends_coeff (x : S₀) (h : ∀ σ : Gal(L/K), actClosure R σ x = x) :
    ∃ r : R, algebraMap R L r = x.val := by
  have he : x.val ∈ (⊥ : IntermediateField K L) := by
    rw [← IsGalois.fixedField_top,IntermediateField.mem_fixedField_iff]
    exact fun σ _ => congrArg Subtype.val (h σ)
  obtain ⟨z,hz⟩ := IntermediateField.mem_bot.mp he
  have hi : IsIntegral R z :=
    IsIntegral.tower_bot (algebraMap K L).injective (hz.symm ▸ x.property)
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨r,by rw [IsScalarTower.algebraMap_apply R K L,hr,hz]⟩

omit [IsDomain R] in
theorem orbit_coeff (z : S₀) (i : ℕ) :
    ∃ r : R, algebraMap R L r =
      ((rootsPoly (closureOrbit (K := K) ⊤ z)).coeff i).val :=
  descends_coeff (K := K) _ (fun σ => closureOrbit_fixed z (Subgroup.mem_top σ) i)

omit [IsIntegrallyClosed R] [IsGalois K L] in
include K in
theorem integral_height (k : Type) [Field k] [CharZero k] [Algebra k R]
    [Algebra.FiniteType k R] (x : L)
    (h : ∀ (q : Ideal S₀) [q.IsPrime], q.height = 1 →
      ∃ s ∉ q, IsIntegral R (x * s.val)) : IsIntegral R x := by
  haveI := Algebra.FiniteType.isNoetherianRing k R
  haveI := CurveMap.finite_integralClosure k R K L
  haveI := IsIntegralClosure.isFractionRing_of_finite_extension R K L (integralClosure R L)
  haveI : IsNoetherianRing (integralClosure R L) :=
    IsNoetherianRing.of_finite R _
  haveI : IsIntegrallyClosed (integralClosure R L) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension K
  have hx : IsLocalization.IsInteger (integralClosure R L) x := by
    apply integral_of_height_one
    intro q hq hq'
    obtain ⟨s,hs,hs'⟩ := h q hq'
    exact ⟨s,hs,⟨⟨_,hs'⟩,rfl⟩⟩
  obtain ⟨y,rfl⟩ := hx
  exact y.property

end
end ConjectureE.DivisionTheory.Division
