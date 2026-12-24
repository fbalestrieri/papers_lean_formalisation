import ConjectureE.CurveMap.GeometricGeneric

/-! # Geometrically integral covers of geometrically simply connected varieties -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ChowFiniteOrder
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {X Y Z T : Scheme.{0}} {k : Type} [Field k]

open ZeroCycle
theorem simply_connected_square [CharZero k] (p : X ⟶ Spec (.of k)) [Smooth p]
    [IsProper p] [GeometricallyIntegral p] (h : GeometricallySimplyConnected p) :
    GeometricallySimplyConnected (pullback.snd p p ≫ p) := by
  let L := AlgebraicClosure k
  let t := toBase k L
  let a := pullback.snd p t
  obtain ⟨j,sq⟩ := square_change (IsPullback.of_hasPullback p t)
  exact TrivialCovers.of_iso sq.isoPullback.inv (TrivialCovers.binary a a h h)

/-- Descend the triviality of a finite étale cover after passing to
the algebraic closure, in the geometrically connected case. -/
theorem geometric_cover_iso (p : Y ⟶ Spec (.of k)) (h : GeometricallySimplyConnected p)
    (f : X ⟶ Y) [IsFinite f] [Etale f] [GeometricallyIntegral (f ≫ p)] : IsIso f := by
  let L := AlgebraicClosure k
  let t := toBase k L
  haveI : Surjective t := ⟨Function.surjective_to_subsingleton _⟩
  let u := extendMap L (f ≫ p) p f rfl
  have sq := extendMap_square L (f ≫ p) p f rfl
  haveI : IsIntegral (extended L (f ≫ p)) := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := f ≫ p)) L t
  have hi : IsIso u := h _ u inferInstance
    (MorphismProperty.of_isPullback sq.flip ‹IsFinite f›)
    (MorphismProperty.of_isPullback sq.flip ‹Etale f›)
  let P : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  haveI : QuasiCompact t := inferInstanceAs (QuasiCompact (Spec.map _))
  have ha : P (projection L p) :=
    ⟨⟨inferInstanceAs (Surjective (pullback.fst p t)),inferInstanceAs (Flat (pullback.fst p t))⟩,
      inferInstanceAs (QuasiCompact (pullback.fst p t))⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms _) (Q := P) sq ha hi

theorem geometric_normalization_iso [CharZero k] [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) [Smooth p] (h : GeometricallySimplyConnected p)
    (f : X ⟶ Y) [IsAffineHom f] [Smooth f] [GeometricallyIntegral (f ≫ p)]
    [Etale f.fromNormalization] : IsIso f.fromNormalization := by
  haveI := open_dominant_map f
  haveI := finite_type_normalization f p
  haveI : GeometricallyIntegral (f.toNormalization ≫ f.fromNormalization ≫ p) := by
    rw [← Category.assoc,Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  haveI := geometric_descends (f.fromNormalization ≫ p) f.toNormalization
  exact geometric_cover_iso p h f.fromNormalization

end
end ConjectureE.CurveMap
