import ConjectureEGeometry.ChowSchemeNormalization
import ConjectureEGeometry.ChowNormalizationDivisor
import Mathlib.RingTheory.Flat.TorsionFree

/-! # The Dedekind property of a finite normalization

For a Noetherian domain of dimension at most one, the integral closure in its
fraction field is a Dedekind domain when it is finite as a module.
-/
open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
universe u v
variable (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
  (L : Type v) [Field L] [Algebra A L] [IsFractionRing A L]
local instance normalization_fraction : IsFractionRing (integralClosure A L) L :=
  integralClosure.isFractionRing_of_finite_extension L L

theorem normalization_dedekind [Module.Finite A (integralClosure A L)] :
    IsDedekindDomain (integralClosure A L) := by
  let B := integralClosure A L
  letI : Ring.DimensionLEOne A := ⟨fun hP prime => prime.isMaximal_of_ne_bot hP⟩
  apply (isDedekindDomain_iff B L).mpr
  refine ⟨inferInstance, IsNoetherianRing.of_finite A B, inferInstance, ?_⟩
  intro x hx
  exact ⟨⟨x,isIntegral_trans (R := A) x hx⟩,rfl⟩

end
end ConjectureEGeometry.ChowFiniteOrder
