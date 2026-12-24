import ConjectureE.ComparisonTheory.TransferChart
import ConjectureE.ComparisonTheory.TransferFinite
import ConjectureE.GeometricCohomology.Jets.Continuation

/-! # Local connectedness of traces on smooth integral complex schemes -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ZeroCycles

namespace Transfer

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement Godement.System

theorem open_range (j : S ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec CField) :
    Set.range (overMap j (p := p) rfl) = support ⁻¹' Set.range j := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨support z,rfl⟩
  · intro hx
    rw [overMap_range]
    have hr : Set.range (morphism x) ⊆ Set.range j := by
      rintro _ ⟨y,rfl⟩
      rw [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
      exact hx
    exact ⟨IsOpenImmersion.lift j (morphism x) hr,IsOpenImmersion.lift_fac ..⟩

theorem chart_principal [AlgebraicGeometry.IsIntegral X]
    (j : S ⟶ X) [IsOpenImmersion j] [Nonempty S] (p : X ⟶ Spec CField)
    {A : Type} [CommRing A] [Algebra ℂ A] [Nontrivial A]
    (i : Spec (.of A) ⟶ X) [IsOpenImmersion i] (hi : i ≫ p = sp (algebraMap ℂ A)) :
    ∃ a : A, a ≠ 0 ∧ ∀ z : A →ₐ[ℂ] ℂ, z a ≠ 0 → point i hi z ∈ Set.range (overMap j (p := p) rfl) := by
  have hm := (j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)).inter_open_nonempty _
    i.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := hm
  obtain ⟨_,⟨a,rfl⟩,ha,hA⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens
    (R := A)).isOpen_iff.mp
      (j.isOpenEmbedding.isOpen_range.preimage i.continuous) _ hx
  refine ⟨a,fun e => (PrimeSpectrum.mem_basicOpen a _).mp ha
    (e.symm ▸ x.asIdeal.zero_mem),fun z hz => ?_⟩
  rw [open_range j p]
  exact hA ((PrimeSpectrum.mem_basicOpen a _).mpr (mt
    (Hypersurface.closed_preimage z.toRingHom _).mp hz))

theorem open_basis [AlgebraicGeometry.IsIntegral X] (j : S ⟶ X) [IsOpenImmersion j]
    [Nonempty S] (p : X ⟶ Spec CField) [Smooth p] :
    Meridian.ConnectedBasis (overMap j (p := p) rfl) := by
  intro x W hw
  obtain ⟨A,i,c,m,hi,hx,hf,hf'⟩ := Comparison.affine_chart p (support x)
  letI : Algebra ℂ A := c.toAlgebra
  haveI := hf'.toAlgebra
  haveI : Nonempty (Spec A) := ⟨hx.choose⟩
  haveI := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion i)
  have he : i ≫ p = sp (algebraMap ℂ A) := hf
  obtain ⟨e,rfl⟩ := point_morphism i he x hx
  have hj := open_embedding_over j (p := p) rfl
  obtain ⟨V,hV,hv,hc⟩ := chart_trace (m := m)
    (hj.isOpen_range.preimage (point_continuous i he)) (chart_principal j p i he)
    e ((point_continuous i he).continuousAt hw)
  refine ⟨point i he '' V,(point_embedding i he).image_mem_nhds.mpr hV,
    Set.image_subset_iff.mpr hv,?_⟩
  rw [hj.isInducing.isPathConnected_iff,Set.image_preimage_eq_inter_range,
    ← Set.image_inter_preimage]
  exact hc.image (point_continuous i he)

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
