import ConjectureE.ComparisonTheory.ProjectionOpen
import ConjectureE.GeometricCohomology.PolynomialOpen
import ConjectureE.ComparisonTheory.EtaleProjection

/-! # A finite projection with controlled sheets over a marked point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ComplexPoints

namespace ConjectureE.ComparisonTheory
open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.Cohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 760000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n r : ℕ}

open Hypersurface SpreadCover Topology TopologicalSpace Projection

theorem projection_test : ProjectionTest := by
  intro A hA hD hC hft m u hu x hx W w hw hW hn
  obtain ⟨e,he⟩ := marked (A := A) x hx
  let r := sp (MvPolynomial.aeval (R := ℂ) u).toRingHom
  haveI : Etale r := HasRingHomProperty.Spec_iff.mpr hu
  have hd : ringKrullDim A = ↑m := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact SmoothDimension.etale_dimension r
  obtain ⟨y⟩ := hn
  obtain ⟨_,⟨_,⟨d,rfl⟩,rfl⟩,hdx,hsub⟩ :=
    (PrimeSpectrum.isBasis_basic_opens (R := A)).exists_subset_of_mem_open
      (show w y ∈ Set.range w from Set.mem_range_self y) w.isOpenMap.isOpen_range
  have hd' : d ≠ 0 := by
    intro e
    exact hdx (e.symm ▸ (w y : PrimeSpectrum A).asIdeal.zero_mem)
  obtain ⟨φ,hfin,hflat,h⟩ := projection e u hu hd hd'
  rw [he] at h
  let π := sp φ.toRingHom
  let p := sp (algebraMap ℂ (Polys m))
  haveI : Smooth p := (HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMap ℂ (Polys m)))).mpr
      (RingHom.smooth_algebraMap.mpr (show Algebra.Smooth ℂ (MvPolynomial (Fin m) ℂ) from {}))
  haveI : IsFinite π := (IsFinite.SpecMap_iff _).mpr hfin
  haveI : Flat π := HasRingHomProperty.Spec_iff.mpr hflat
  haveI : AlgebraicGeometry.IsIntegral (Spec (.of (Polys m))) :=
    (affine_isIntegral_iff _).mpr inferInstance

  refine ⟨_,p,inferInstance,inferInstance,inferInstance,contractible m,π,inferInstance,
    finite_surjective π,(sp_comp _ _).trans (congrArg sp φ.comp_algebraMap),?_,?_⟩
  · apply etale_above
    intro z hz
    exact SheafLift.Purity.etale_near φ.toRingHom hfin z
      (h (z : PrimeSpectrum A).asIdeal (congrArg PrimeSpectrum.asIdeal hz)).1
  · intro z hz hne
    apply hsub
    exact (h (z : PrimeSpectrum A).asIdeal (congrArg PrimeSpectrum.asIdeal hz)).2.resolve_left
      (fun he => hne (PrimeSpectrum.ext he))

end
end ConjectureE.ComparisonTheory
