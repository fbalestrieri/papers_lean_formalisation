import ConjectureE.SmoothDimension.RelativeDimension
import ConjectureE.CurveMap.NormalCurveCompletion
import ConjectureE.EtaleFibre.GenericIdempotents

/-! # Normality of integral smooth varieties -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors TensorProduct
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

theorem etale_fraction (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain R] [IsDomain S] [Algebra.Etale R S] :
    IsFractionRing S (S ⊗[R] FractionRing R) := by
  let K := FractionRing R
  let T := S ⊗[R] K
  let M := Algebra.algebraMapSubmonoid S R⁰
  have hm : M ≤ S⁰ := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R S)).mpr
        (nonZeroDivisors.ne_zero hx))
  haveI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors _ hm
  let e := Algebra.TensorProduct.comm R S K
  haveI : Module.Finite K (K ⊗[R] S) := Module.Finite.of_quasiFinite
  haveI := IsArtinianRing.of_finite K (K ⊗[R] S)
  haveI : IsDomain (K ⊗[R] S) := Function.Injective.isDomain e.symm e.symm.injective
  have hf : IsField T := e.toRingEquiv.toMulEquiv.isField
    (IsArtinianRing.isField_of_isDomain _)
  letI : Field T := hf.toField
  refine IsLocalization.of_le M S⁰ hm ?_
  intro r hr
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsLocalization.injective T hm)).mpr
    (nonZeroDivisors.ne_zero hr))

theorem normal_etale_algebra (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain R] [IsDomain S] [IsIntegrallyClosed R] [Algebra.Etale R S] :
    IsIntegrallyClosed S := by
  let K := FractionRing R
  haveI := etale_fraction R S
  apply (isIntegrallyClosed_iff (S ⊗[R] K)).mpr
  intro x hx
  exact EtaleFibre.lift_integral (A := R) hx

/-- Local étale coordinates reduce normality to polynomial rings. -/
theorem normal_smooth {X : Scheme.{0}} {k : Type} [Field k]
    [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] : NormalStalks X := by
  intro x
  obtain ⟨S,j,f,n,_,⟨y,rfl⟩,_,hf⟩ := SmoothDimension.chart_dimension p x
  obtain ⟨g,_,hg⟩ := hf.exists_etale_mvPolynomial
  let B := MvPolynomial (Fin n) k
  letI : Algebra B S := g.toAlgebra
  haveI : Algebra.Etale B S := RingHom.etale_algebraMap.mp hg
  haveI : Nonempty (Spec S) := ⟨y⟩
  haveI : IsDomain S := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion j)
  haveI := normal_etale_algebra B S
  haveI : IsIntegrallyClosed (Localization.AtPrime y.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ y.asIdeal.primeCompl y.asIdeal.primeCompl_le_nonZeroDivisors
  haveI : IsIntegrallyClosed ((Spec S).presheaf.stalk y) :=
    IsIntegrallyClosed.of_equiv (Spec.stalkIso S y).symm.commRingCatIsoToRingEquiv
  exact IsIntegrallyClosed.of_equiv (asIso (j.stalkMap y)).symm.commRingCatIsoToRingEquiv

end
end ConjectureE.CurveMap
