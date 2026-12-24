import ConjectureE.CurveMap.FiniteNormalization
import ConjectureEGeometry.MarkedMultiplicity
import ConjectureEGeometry.ChowCurveImage
import ConjectureEGeometry.ClosedPointChartDimension

/-! # Completing a curve over a variety

Factor a nonconstant map from an integral curve as an open immersion
followed by a finite morphism. Only the source map must be separated.
-/

open CategoryTheory AlgebraicGeometry ConjectureEGeometry Set
open ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.CorrespondenceCycles
namespace ConjectureE.CurveMap
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

/-- Formation of the schematic image preserves integrality. -/
theorem integral_image {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    [IsIntegral X] : IsIntegral f.image := by
  haveI : IsReduced f.image := schematicImage_reduced f
  haveI : IrreducibleSpace f.image := by
    rw [irreducibleSpace_def]
    convert! ((IrreducibleSpace.isIrreducible_univ X).image _
      f.toImage.continuous.continuousOn).closure
    simpa using f.toImage.denseRange.closure_range.symm
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- An open immersion of integral varieties preserves dimension. -/
theorem dim_open {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (j : X ⟶ Y) [IsOpenImmersion j] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  haveI := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := nonempty_inter_closedPoints (range_nonempty j)
    j.isOpenEmbedding.isOpen_range.isLocallyClosed
  have h : x ∈ closedPoints X :=
    preimage_closedPoints_subset j.isOpenEmbedding.injective j.continuous hx
  rw [← closedPoint_coheight (j ≫ p) x h, ← closedPoint_coheight p (j x) hx,
    coheight_eq_of_isOpenImmersion]

variable {Y : Scheme.{u}} (C : Curve.{u}) (g : C.scheme ⟶ Y)

/-- A finite type nonconstant map from a curve has finite fibres
over a Jacobson target. A nonclosed point can only have the generic
point of the curve in its fibre. -/
theorem quasiFinite_of_nonconstant [LocallyOfFiniteType g] [JacobsonSpace Y]
    (hn : ¬ (range g).Subsingleton) : LocallyQuasiFinite g := by
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  by_cases h : IsClosed ({y} : Set Y)
  · apply proper_closed_finite C.dimension.le (h.preimage g.continuous)
    intro eq
    apply hn
    rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩
    have allx (t : C.scheme) : g t = y :=
      show t ∈ g ⁻¹' ({y} : Set Y) from eq ▸ mem_univ t
    exact (allx x).trans (allx z).symm
  · refine (finite_singleton (genericPoint C.scheme)).subset ?_
    intro x hx
    by_contra ne
    apply h
    rw [← show g x = y from hx]
    exact g.closePoints_subset_preimage_closedPoints (ChowCurveImage.closed_of_ne_generic C ne)

variable {k : Type u} [Field k] [CharZero k] (p : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [LocallyOfFiniteType g] [IsSeparated g]

include p in
theorem complete_dominant [IsIntegral Y] [IsDominant g] [LocallyQuasiFinite g] :
    ∃ (D : Curve.{u}) (j : C.scheme ⟶ D.scheme) (b : D.scheme ⟶ Y),
      IsOpenImmersion j ∧ IsFinite b ∧ j ≫ b = g := by
  haveI := finite_normalization g p
  haveI := LocallyOfFiniteType.isLocallyNoetherian (g.fromNormalization ≫ p)
  haveI := QuasiCompact.compactSpace_of_compactSpace (g.fromNormalization ≫ p)
  haveI : IsNoetherian g.normalization := ⟨⟩
  let D : Curve := ⟨g.normalization,
    (dim_open g.toNormalization (g.fromNormalization ≫ p)).symm.trans C.dimension⟩
  exact ⟨D, g.toNormalization, g.fromNormalization, inferInstance, inferInstance,
    g.toNormalization_fromNormalization⟩

include p in
/-- Zariski main factorization with finite second arrow, including
when the curve maps into a proper closed subset of the target. -/
theorem complete (hn : ¬ (range g).Subsingleton) :
    ∃ (D : Curve.{u}) (j : C.scheme ⟶ D.scheme) (b : D.scheme ⟶ Y),
      IsOpenImmersion j ∧ IsFinite b ∧ j ≫ b = g := by
  haveI := LocallyOfFiniteType.jacobsonSpace p
  haveI := quasiFinite_of_nonconstant C g hn
  haveI := integral_image g
  let f := g.toImage
  have he : f ≫ g.imageι = g := g.toImage_imageι
  haveI : LocallyOfFiniteType (f ≫ g.imageι) := by rw [he]; infer_instance
  haveI : IsSeparated (f ≫ g.imageι) := by rw [he]; infer_instance
  haveI : LocallyQuasiFinite (f ≫ g.imageι) := by rw [he]; infer_instance
  haveI := locallyOfFiniteType_of_comp f g.imageι
  haveI := IsSeparated.of_comp f g.imageι
  haveI := LocallyQuasiFinite.of_comp f g.imageι
  obtain ⟨D,j,b,hj,hb,h⟩ := complete_dominant C f (g.imageι ≫ p)
  exact ⟨D,j,b ≫ g.imageι,hj,inferInstance, by rw [← Category.assoc, h, he]⟩

end
end ConjectureE.CurveMap
