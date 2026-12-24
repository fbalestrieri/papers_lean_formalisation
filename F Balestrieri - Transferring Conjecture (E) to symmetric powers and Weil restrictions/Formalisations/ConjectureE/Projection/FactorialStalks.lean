import ConjectureE.Projection.FactorialChart
import ConjectureE.SheafLift.GaloisTests

/-! # The local rings of smooth varieties in characteristic zero are factorial -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {X : Scheme.{0}} {k : Type} [Field k] [CharZero k]

theorem factorial_integral [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] (x : X) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  obtain ⟨S,j,_,_,_,⟨y,rfl⟩,_,hf⟩ := SmoothDimension.chart_dimension p x
  obtain ⟨g,_,hg⟩ := hf.exists_etale_mvPolynomial
  haveI : Nonempty (Spec S) := ⟨y⟩
  haveI : IsDomain S := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion j)
  let e := (Spec.stalkIso S y).symm.commRingCatIsoToRingEquiv
  let e' := (asIso (j.stalkMap y)).symm.commRingCatIsoToRingEquiv
  exact e'.toMulEquiv.uniqueFactorizationMonoid
    (e.toMulEquiv.uniqueFactorizationMonoid (factorial_etale g hg y.asIdeal))

/-- Every stalk of a smooth scheme over a field of characteristic zero
is a unique factorization domain. -/
theorem factorial_stalk (p : X ⟶ Spec (.of k)) [Smooth p] (x : X) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  obtain ⟨B,hB,i,_,y,rfl⟩ := SheafLift.integral_chart p x
  haveI : IsIntegral (Spec B) := (affine_isIntegral_iff B).mpr hB
  haveI := EtaleScheme.stalk_over_field p (i y)
  exact (asIso (i.stalkMap y)).symm.commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid
    (factorial_integral (i ≫ p) y)

end
end ConjectureE.Projection
