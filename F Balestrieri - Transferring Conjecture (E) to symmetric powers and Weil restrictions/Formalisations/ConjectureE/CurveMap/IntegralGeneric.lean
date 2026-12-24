import ConjectureE.CurveMap.NormalizationTransport

/-! # Integral generic fibres and dominant base change -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ChowFiniteOrder
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {X Y Z T : Scheme.{0}} {k : Type} [Field k]

theorem integral_of_scheme_dense [IsIntegral X] (f : X ⟶ Y)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] : IsIntegral Y := by
  refine (isIntegral_iff_irreducibleSpace_and_isReduced Y).mpr
    ⟨(irreducibleSpace_def Y).mpr ?_,IsSchemeTheoreticallyDominant.isReduced f⟩
  have h := ((irreducibleSpace_def X).mp inferInstance).image f f.continuous.continuousOn
  rw [Set.top_eq_univ,Set.image_univ] at h
  simpa only [Set.top_eq_univ,denseRange_iff_closure_range.mp f.denseRange] using h.closure

theorem integral_of_flat_pullback [IsIntegral T]
    {i : T ⟶ X} {a : T ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    [IsDominant f] [QuasiCompact f] [Flat g] [AlgebraicGeometry.IsReduced Y]
    (sq : IsPullback i a f g) : IsIntegral Z := by
  haveI := IsSchemeTheoreticallyDominant.of_isDominant f
  haveI := IsSchemeTheoreticallyDominant.of_isPullback sq
  haveI : QuasiCompact a := MorphismProperty.of_isPullback sq ‹QuasiCompact f›
  exact integral_of_scheme_dense a

theorem generic_dominant (X : Scheme.{0}) [IsIntegral X] : IsDominant (genericMorphism X) := by
  constructor
  intro x
  apply closure_mono _ (specializes_iff_mem_closure.mp
    (show genericPoint X ⤳ x from (genericPoint_spec X).specializes trivial))
  exact Set.singleton_subset_iff.mpr ⟨_,Scheme.fromSpecStalk_closedPoint⟩

theorem generic_integral [IsIntegral X] [IsIntegral Y]
    {i : T ⟶ X} {a : T ⟶ Spec Y.functionField} {f : X ⟶ Y}
    [Smooth f] [QuasiCompact f] (sq : IsPullback i a f (genericMorphism Y)) :
    IsIntegral T := by
  haveI := open_dominant_map f
  haveI : Flat i := MorphismProperty.of_isPullback sq.flip
    (GenericMultiplicity.flat_fromSpecStalk _ _)
  haveI := sq.mono_fst_of_mono
  haveI : Smooth a := MorphismProperty.of_isPullback sq ‹Smooth f›
  haveI : QuasiCompact a := MorphismProperty.of_isPullback sq ‹QuasiCompact f›
  obtain ⟨u,hu,-⟩ := Scheme.exists_preimage_of_isPullback sq (genericPoint X)
    (IsLocalRing.closedPoint Y.functionField)
    ((generic_image f).trans Scheme.fromSpecStalk_closedPoint.symm)
  have h : IsGenericPoint u Set.univ := by
    refine isGenericPoint_iff_specializes.mpr fun t => ⟨fun _ => trivial,fun _ => ?_⟩
    obtain ⟨v,hv,he⟩ := Flat.generalizingMap i
      (show genericPoint X ⤳ i t from (genericPoint_spec X).specializes trivial)
    rwa [i.injective (he.trans hu.symm)] at hv
  haveI : IrreducibleSpace T := (irreducibleSpace_def T).mpr h.isIrreducible
  exact smooth_integral_of_connected a

/-- A flat family with geometrically integral generic fibre remains
integral after pullback along any dominant map from an integral scheme. -/
theorem integral_of_geometric_generic [IsIntegral Y] [IsIntegral Z]
    {i : T ⟶ X} {a : T ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    [Flat f] [IsDominant g] (sq : IsPullback i a f g)
    (h : GeometricallyIntegral (pullback.snd f (genericMorphism Y))) : IsIntegral T := by
  let c := IsPullback.of_hasPullback a (genericMorphism Z)
  let d := IsPullback.of_hasPullback f (genericMorphism Y)
  have e := c.paste_horiz sq
  rw [← pull_spec g] at e
  let u := pullback.fst a (genericMorphism Z) ≫ i
  let v := pullback.snd a (genericMorphism Z)
  let j := d.lift u (v ≫ genericMap g)
    (show u ≫ f = (v ≫ genericMap g) ≫ genericMorphism Y from
      e.w.trans (Category.assoc ..).symm)
  have t : IsPullback j v (pullback.snd f (genericMorphism Y)) (genericMap g) :=
    IsPullback.of_right (by rw [show j ≫ pullback.fst _ _ = u from d.lift_fst ..]; exact e)
      (d.lift_snd ..) d
  haveI : IsIntegral (pullback a (genericMorphism Z)) :=
    h.geometrically_isIntegral (genericMap g) _ _ t
  haveI := generic_dominant Z
  haveI : Flat a := MorphismProperty.of_isPullback sq ‹Flat f›
  exact integral_of_flat_pullback c.flip

end
end ConjectureE.CurveMap
