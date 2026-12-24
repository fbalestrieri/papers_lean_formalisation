import ConjectureEGeometry.BrauerTransferBaseChange
import ConjectureEGeometry.BrauerFibreTrace
import Mathlib.RingTheory.HopkinsLevitzki

/-! # Restriction and transfer for a finite field extension

In characteristic zero the extension of spectra is finite étale. Restriction
followed by cohomological transfer multiplies a Brauer class by the extension
degree.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.BrauerFibreTrace
open EtaleBrauer ZeroCycles
noncomputable section
universe u v
variable {k K L : Type u} [Field k] [Field K] [Field L] [CharZero K]
    (ψ : K →+* L) (hψ : ψ.Finite)
local notation "f" => Spec.map (CommRingCat.ofHom ψ)

include hψ in
local instance finiteFieldMap : IsFinite f := (IsFinite.SpecMap_iff _).mpr hψ

include hψ in
local instance etaleFieldMap : Etale f := by
  letI := ψ.toAlgebra
  letI : Module.Finite K L := hψ
  letI : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  letI : Algebra.Etale K L := {finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance}
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr (inferInstanceAs (Algebra.Etale K L)))

/-- The transfer uses the norm on the small étale site of the two spectra. -/
def fieldTransfer : Brauer (Spec (.of L)) →+ Brauer (Spec (.of K)) :=
  @finiteEtaleBrauerTransfer _ _ f (finiteFieldMap ψ hψ) (etaleFieldMap ψ hψ)

theorem fieldTransfer_pullback (a : Brauer (Spec (.of K))) :
    fieldTransfer ψ hψ (brauerPullback f a) = fieldDegree ψ • a := by
  letI := finiteFieldMap ψ hψ
  letI := etaleFieldMap ψ hψ
  letI := finiteEtaleDirectImage_exact f
  apply finiteFlatTransfer_pullback
  intro x
  letI := ψ.toAlgebra
  letI : Module.Finite K L := hψ
  exact (Scheme.Hom.finrank_SpecMap_algebraMap K L x).trans
    (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K) (M := L)) x)

end
end ConjectureEGeometry.BrauerFibreTrace
