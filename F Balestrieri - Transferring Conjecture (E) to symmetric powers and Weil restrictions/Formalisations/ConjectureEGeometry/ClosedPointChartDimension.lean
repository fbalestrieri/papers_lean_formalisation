import ConjectureEGeometry.CorrespondenceFieldDimension
import ConjectureEGeometry.PolynomialClosedPointDimension
import Mathlib.RingTheory.TotallySplit

/-! # Closed points and the dimension of an integral scheme over a field

Two nonempty affine charts of an integral scheme locally of finite type
over a field contain a common closed point. Its stalk computes its
codimension in either chart. This passes the affine height formula for
maximal ideals to arbitrary schemes, without choosing a global chart.
-/
open CategoryTheory AlgebraicGeometry
namespace ConjectureEGeometry.CorrespondenceCycles
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsIntegral X]

include p in
private theorem affineChart_coheight {A : CommRingCat.{u}} (i : Spec A ⟶ X)
    [IsOpenImmersion i] (a : Spec A) (ha : i a ∈ closedPoints X) :
    (Order.coheight (i a) : WithBot ℕ∞) = topologicalKrullDim (Spec A) := by
  haveI : Nonempty (Spec A) := ⟨a⟩
  haveI : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion i)
  let g := i ≫ p
  letI : Algebra k A := (Spec.preimage g).hom.toAlgebra
  have eq : Spec.map (CommRingCat.ofHom (algebraMap k A)) = g := Spec.map_preimage g
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) := eq ▸ inferInstanceAs (LocallyOfFiniteType (i ≫ p))
  haveI : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom (algebraMap k A))).mp inferInstance)
  have closed : a ∈ closedPoints (Spec A) :=
    preimage_closedPoints_subset i.isOpenEmbedding.injective i.continuous ha
  rw [coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight]
  haveI : a.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal a).mp closed
  exact (height_maximal_finiteType_domain k A a.asIdeal).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := A)).symm

include p in
/-- Both chart dimensions are the codimension of their common closed point. -/
theorem affineChartDimensions_eq {A B : CommRingCat.{u}}
    (i : Spec A ⟶ X) (j : Spec B ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    [Nonempty (Spec A)] [Nonempty (Spec B)] :
    topologicalKrullDim (Spec A) = topologicalKrullDim (Spec B) := by
  haveI := LocallyOfFiniteType.jacobsonSpace p
  have oi := i.isOpenEmbedding.isOpen_range
  have oj := j.isOpenEmbedding.isOpen_range
  obtain ⟨x, ⟨⟨a,ha⟩,⟨b,hb⟩⟩, hx⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter oi oj (Set.range_nonempty i) (Set.range_nonempty j)) (oi.inter oj).isLocallyClosed
  rw [← affineChart_coheight p i a (ha ▸ hx), ← affineChart_coheight p j b (hb ▸ hx), ha, hb]

include p in
/-- The codimension of every closed point of the integral scheme equals
its global Krull dimension. -/
theorem closedPoint_coheight (x : X) (hx : x ∈ closedPoints X) :
    (Order.coheight x : WithBot ℕ∞) = topologicalKrullDim X := by
  obtain ⟨A,i,hi,a,rfl⟩ := Scheme.exists_Spec_apply_eq x
  haveI : Nonempty (Spec A) := ⟨a⟩
  rw [affineChart_coheight p i a hx]
  refine le_antisymm (IsInducing.topologicalKrullDim_le i.isOpenEmbedding.isInducing) ?_
  apply dimension_le_of_charts
  intro y
  obtain ⟨B,j,hj,b,hb⟩ := Scheme.exists_Spec_apply_eq y
  haveI : Nonempty (Spec B) := ⟨b⟩
  exact ⟨_, j, hj, ⟨b,hb⟩, (affineChartDimensions_eq p j i).le⟩

end
end ConjectureEGeometry.CorrespondenceCycles
