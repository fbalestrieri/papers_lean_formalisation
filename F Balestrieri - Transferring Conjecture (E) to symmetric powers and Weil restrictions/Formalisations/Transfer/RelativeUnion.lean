import Transfer.WeilFamilies

/-! Disjoint union of finite flat families, with all scheme-theoretic multiplicities. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveWeil
open ConjectureEGeometry.FlatCurvePullback ConjectureEGeometry.EtaleCurvePullback
open ConjectureE.ZeroCycle
open scoped Polynomial
open scoped TensorProduct
noncomputable section

namespace ConjectureE.Transfer.Weil.Relative

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {Z D Y T S U : Scheme.{0}}

theorem inl_closed (Z Y : Scheme.{0}) :
    IsClosedImmersion (coprod.inl : Z ⟶ Z ⨿ Y) := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [← (isCompl_range_inl_inr Z Y).symm.compl_eq]
  exact (Scheme.Hom.isOpenMap _).isOpen_range.isClosed_compl

theorem inr_closed (Z Y : Scheme.{0}) :
    IsClosedImmersion (coprod.inr : Y ⟶ Z ⨿ Y) := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [← (isCompl_range_inl_inr Z Y).compl_eq]
  exact (Scheme.Hom.isOpenMap _).isOpen_range.isClosed_compl

theorem desc_flat (f : Z ⟶ S) (g : Y ⟶ S) [Flat f] [Flat g] : Flat (coprod.desc f g) := by
  refine IsZariskiLocalAtSource.of_openCover (P := @Flat) (coprodOpenCover.{0,0} Z Y) ?_
  rintro (_ | _)
  · change Flat (coprod.inl ≫ coprod.desc f g)
    rw [coprod.inl_desc]
    infer_instance
  · change Flat (coprod.inr ≫ coprod.desc f g)
    rw [coprod.inr_desc]
    infer_instance

open IsLocalRing in
theorem immersion_length (i : Z ⟶ Y) [IsClosedImmersion i] (x : Z) :
    fibreLength i x = 1 := by
  let B := Z.presheaf.stalk x
  haveI : IsSimpleModule B (B ⧸ maximalIdeal B) := isSimpleModule_iff_quot_maximal.mpr
    ⟨_, maximalIdeal.isMaximal B, ⟨LinearEquiv.refl B _⟩⟩
  unfold fibreLength localFibreIdeal
  rw [map_maximalIdeal_of_surjective _ (i.stalkMap_surjective x), Module.length_eq_one]
  rfl

theorem pull_clopen (i : Z ⟶ Y) [IsClosedImmersion i] [Flat i]
    (q : Y ⟶ S) [IsFinite q] (f : Z ⟶ S) [IsFinite f] (h : i ≫ q = f)
    (z : ZeroCycle S) (x : ClosedPoint Z) :
    FreeAbelianGroup.coeff (ZeroCycles.imagePoint i x) (pullCycles q z) =
      FreeAbelianGroup.coeff x (pullCycles f z) := by
  rw [← pull_congr h, pull_comp, coeff_pullCycles i, immersion_length, Nat.cast_one, mul_one]

theorem pull_union (f : Z ⟶ S) (g : Y ⟶ S) [IsFinite f] [IsFinite g]
    [IsClosedImmersion (coprod.inl : Z ⟶ Z ⨿ Y)] [IsClosedImmersion (coprod.inr : Y ⟶ Z ⨿ Y)]
    (z : ZeroCycle S) :
    pullCycles (coprod.desc f g) z =
      ZeroCycles.pushforward coprod.inl (pullCycles f z) +
      ZeroCycles.pushforward coprod.inr (pullCycles g z) := by
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro x
  change FreeAbelianGroup.coeff x _ = FreeAbelianGroup.coeff x (_ + _)
  rw [map_add]
  by_cases hx : x.val ∈ Set.range (coprod.inl : Z ⟶ Z ⨿ Y)
  · obtain ⟨u, rfl⟩ := closedPointPreimage _ x hx
    rw [coeff_push_on, coeff_push_off, add_zero, pull_clopen _ _ f (coprod.inl_desc _ _)]
    rintro ⟨v, hv⟩
    exact inr_ne_inl Z Y u.val v hv
  · have hy : x.val ∈ Set.range (coprod.inr : Y ⟶ Z ⨿ Y) := by
      rw [← (isCompl_range_inl_inr Z Y).compl_eq]
      exact hx
    obtain ⟨v, rfl⟩ := closedPointPreimage _ x hy
    rw [coeff_push_off _ _ hx, coeff_push_on, zero_add, pull_clopen _ _ g (coprod.inr_desc _ _)]

end ConjectureE.Transfer.Weil.Relative
