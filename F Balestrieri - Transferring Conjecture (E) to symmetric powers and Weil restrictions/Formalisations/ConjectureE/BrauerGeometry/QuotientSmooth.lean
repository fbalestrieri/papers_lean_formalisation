import ConjectureE.BrauerGeometry.QuotientFree

/-! # Smoothness of the unordered configuration space -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Quotient
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal SheafLift
open AffineSymmetricPower ProjectiveQuotient SymmetricPowerCharts ProjectiveSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ ι : Type} [Field k] {X V T U Y Z S : Scheme.{0}} {m : ℕ}
    [Fintype ι] [DecidableEq ι] (p : X ⟶ space k)
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))

variable [IsClosedImmersion i] [Infinite k] (m : ℕ)
local notation "G" => (Set.univ : Set (Equiv.Perm (Fin m)))
local notation "ε" => (∅ : Set (Equiv.Perm (Fin m)))
local notation "s" => quotientStructure p (i := i) G
local notation "t" => quotientStructure p (i := i) ε
local notation "N" => globalConfiguration p (i := i) (Fin m)

omit [Infinite k] in
theorem unordered_over (U : ProjectiveChart i) :
    unorderedChart p U (Fin m) ≫ s = spec (algebraMap k (invariantRing k (sections p U) (Fin m))) := by
  rw [unorderedChart,Category.assoc,chart_structure]
  change spec _ ≫ spec _ = _
  rw [spec_comp]
  rfl

theorem smooth_at (hp : Variety p) (U : ProjectiveChart i)
    (x : space (invariantRing k (sections p U) (Fin m)))
    (hx : x ∈ configurationOpen k (sections p U) (Fin m)) :
    ∃ (V : Scheme.{0}) (a : V ⟶ globalQuotient p G (i := i)), IsOpenImmersion a ∧
      unorderedChart p U (Fin m) x ∈ Set.range a ∧ Smooth (a ≫ s) := by
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  have h := Symmetric.ordered_geometry (Symmetric.Atlas.ordered_product p (i := i) (ι := Fin m))
  haveI := h.1
  haveI := h.2
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton t
  let W := ProductAlgebra k (sections p U) (Fin m)
  let D := invariantRing k (sections p U) (Fin m)
  obtain ⟨y,rfl⟩ := ordered_prime x
  haveI : Nonempty (space W) := ⟨y⟩
  haveI : IsDomain W := (affine_isIntegral_iff _).mp
    (isIntegral_of_isOpenImmersion (Symmetric.Atlas.coordChart p U (Fin m)))
  haveI : Algebra.Smooth k W := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom (algebraMap k W))).mp
      (by change Smooth (spec _); rw [← Symmetric.Atlas.coordChart_over p U]; infer_instance))
  haveI : Algebra.FiniteType k D := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap k D))).mp
      (by change LocallyOfFiniteType (spec _); rw [← unordered_over p i m U]; infer_instance))
  obtain ⟨d,hd,hs⟩ := affine_free y hx
  let j := Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away d)))
  have hj : Symmetric.Atlas.forget k (sections p U) (Fin m) y ∈ Set.range j := by
    exact (eq_iff_iff.mp congr(Symmetric.Atlas.forget k (sections p U) (Fin m) y ∈
      $(PrimeSpectrum.localization_away_comap_range (Localization.Away d) d))).mpr hd
  obtain ⟨z,hz⟩ := hj
  refine ⟨_,j ≫ unorderedChart p U (Fin m),inferInstance,⟨z,congrArg (unorderedChart p U (Fin m)) hz⟩,?_⟩
  rw [Category.assoc,unordered_over]
  change Smooth (spec _ ≫ spec _)
  rw [spec_comp,← IsScalarTower.algebraMap_eq k D (Localization.Away d)]
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr hs)

theorem smooth (hp : Variety p) :
    Smooth (configurationStructure p (i := i) (Fin m)) := by
  apply SmoothDimension.source_local (@Smooth)
  intro x
  obtain ⟨U,⟨z,hz⟩,e⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
  obtain ⟨V,a,ha,hw,hs⟩ := smooth_at p i m hp U z hz
  refine ⟨_,pullback.snd a (N).ι,inferInstance,?_,?_⟩
  · rw [Scheme.Pullback.range_snd,Set.mem_preimage]
    change x.val ∈ Set.range a
    rw [← e]
    exact hw
  rw [configurationStructure,← Category.assoc,← pullback.condition,Category.assoc]
  infer_instance

end
end ConjectureE.BrauerGeometry.Quotient
