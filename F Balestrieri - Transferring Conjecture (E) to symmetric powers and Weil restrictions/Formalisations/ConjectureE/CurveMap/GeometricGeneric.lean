import ConjectureE.CurveMap.GeometricSquare

/-! # Geometric integrality after arbitrary dominant base change -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ChowFiniteOrder
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {X Y Z T : Scheme.{0}} {k : Type} [Field k]

open Ultra

local instance : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) IsIntegral :=
  ⟨fun e h => @IsIntegral.of_isIso _ _ h e.hom _⟩

attribute [local instance] open_dominant_map normalization_dominant affine_change

theorem generic_geometric_of_normalization [IsIntegral X] [IsIntegral Y] [CharZero k]
    (p : Y ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] (f : X ⟶ Y)
    [Smooth f] [IsAffineHom f] [IsIso f.fromNormalization] :
    GeometricallyIntegral (pullback.snd f (genericMorphism Y)) := by
  haveI := integral_pair f f (f ≫ p)
  exact generic_geometric_of_square p f

theorem geometric_dominant {F : Type} [Field F] [IsIntegral Y]
    {i : T ⟶ X} {a : T ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    [Flat f] [IsDominant g] (sq : IsPullback i a f g)
    (h : GeometricallyIntegral (pullback.snd f (genericMorphism Y)))
    (q : Z ⟶ Spec (.of F)) [GeometricallyIntegral q] : GeometricallyIntegral (a ≫ q) := by
  constructor
  apply (geometrically_iff_of_isClosedUnderIsomorphisms (P := IsIntegral)).mpr
  intro L _ t
  haveI : Surjective t := ⟨fun _ => ⟨IsLocalRing.closedPoint L,Subsingleton.elim _ _⟩⟩
  let c := IsPullback.of_hasPullback (a ≫ q) t
  let d := IsPullback.of_hasPullback q t
  let u := pullback.fst (a ≫ q) t
  let v := pullback.snd (a ≫ q) t
  let j := d.lift (u ≫ a) v ((Category.assoc ..).trans c.w)
  have e : IsPullback u j a (pullback.fst q t) :=
    IsPullback.of_bot (by rw [show j ≫ pullback.snd q t = v from d.lift_snd ..]; exact c)
      (d.lift_fst ..).symm d
  haveI : IsIntegral (pullback q t) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := q)) L t
  exact integral_of_geometric_generic (e.paste_horiz sq) h

theorem geometric_comp [IsIntegral Y] (p : Y ⟶ Spec (.of k)) [GeometricallyIntegral p]
    (f : X ⟶ Y) [Flat f] (h : GeometricallyIntegral (pullback.snd f (genericMorphism Y))) :
    GeometricallyIntegral (f ≫ p) := by
  have sq : IsPullback (𝟙 X) f f (𝟙 Y) := IsPullback.of_horiz_isIso
    ⟨by rw [Category.id_comp,Category.comp_id]⟩
  exact geometric_dominant sq h p

theorem geometric_comp_section [CharZero k] [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [GeometricallyIntegral p]
    (f : X ⟶ Y) [IsAffineHom f] [Smooth f]
    (s : Spec Y.functionField ⟶ X) (hs : s ≫ f = genericMorphism Y) :
    GeometricallyIntegral (f ≫ p) := by
  haveI := normalization_of_section f p s hs
  exact geometric_comp p f (generic_geometric_of_normalization p f)

/-- The dominant image of a geometrically integral scheme over a field
is geometrically integral when its scheme structure is reduced. -/
theorem geometric_descends [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (.of k)) (f : X ⟶ Y)
    [QuasiCompact f] [IsDominant f] [GeometricallyIntegral (f ≫ p)] :
    GeometricallyIntegral p := by
  constructor
  apply (geometrically_iff_of_isClosedUnderIsomorphisms (P := IsIntegral)).mpr
  intro L _ t
  let c := IsPullback.of_hasPullback (f ≫ p) t
  let d := IsPullback.of_hasPullback p t
  let u := pullback.fst (f ≫ p) t
  let v := pullback.snd (f ≫ p) t
  let j := d.lift (u ≫ f) v ((Category.assoc ..).trans c.w)
  have e : IsPullback u j f (pullback.fst p t) :=
    IsPullback.of_bot (by rw [show j ≫ pullback.snd p t = v from d.lift_snd ..]; exact c)
      (d.lift_fst ..).symm d
  haveI : IsIntegral (pullback (f ≫ p) t) := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := f ≫ p)) L t
  exact integral_of_flat_pullback e

end
end ConjectureE.CurveMap
