import ConjectureE.CurveMap.GeometricTriviality
import ConjectureE.Ultra.PointAgreement

/-! # Smooth families relating point classes and the diagonal -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open CurveMap ConjectureEGeometry.ChowFiniteOrder

variable {k : Type} [Field k] {X S T V : Scheme.{0}} (p : X ⟶ space k) [IsProper p] (n : ℕ)

omit [IsProper p] in
theorem reach_generic [IsIntegral X] (g : T ⟶ pullback p p) [Flat g]
    (x : X) (h : x ∈ Set.range (g ≫ pullback.fst p p)) :
    ∃ t : T, (g ≫ pullback.fst p p) t = x ∧
      (g ≫ pullback.snd p p) t = genericPoint X := by
  obtain ⟨v,hv⟩ := h
  let a := X.fromSpecResidueField x
  let z := IsLocalRing.closedPoint (X.residueField x)
  let c := IsPullback.of_hasPullback (pullback.fst p p) a
  let l := pullback.fst (pullback.fst p p) a
  let d := c.paste_horiz (IsPullback.of_hasPullback p p).flip
  haveI : Flat (l ≫ pullback.snd p p) :=
    MorphismProperty.of_isPullback d.flip (inferInstanceAs (Flat (a ≫ p)))
  obtain ⟨w,hw,-⟩ := Scheme.exists_preimage_of_isPullback c (g v) z
    (hv.trans (X.fromSpecResidueField_apply x z).symm)
  obtain ⟨u,hu,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := l) v w hw.symm
  let r := pullback.snd g l
  let j := pullback.fst g l
  let b := r ≫ l ≫ pullback.snd p p
  obtain ⟨s,-,hs⟩ := Flat.generalizingMap b
    (show genericPoint X ⤳ b u from (genericPoint_spec X).specializes trivial)
  refine ⟨j s,?_,?_⟩
  · rw [← Scheme.Hom.comp_apply,← Category.assoc,show j ≫ g = r ≫ l from pullback.condition,
      Category.assoc,show l ≫ _ = _ from c.w,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
    exact X.fromSpecResidueField_apply _ _
  rw [← Scheme.Hom.comp_apply,← Category.assoc,show j ≫ g = r ≫ l from pullback.condition,
    Category.assoc]
  exact hs

/-- A smooth family of pairs with equal evaluations and a point over
the generic point of the diagonal. -/
structure DiagonalFamily [IsIntegral X] where
  T : Scheme.{0}
  [affine : IsAffine T]
  [integral : IsIntegral T]
  g : T ⟶ pullback p p
  [smooth : Smooth g]
  agree : Agreement p n (g ≫ pullback.fst p p) (g ≫ pullback.snd p p)
  s : Spec X.functionField ⟶ T
  fst : s ≫ g ≫ pullback.fst p p = genericMorphism X
  snd : s ≫ g ≫ pullback.snd p p = genericMorphism X

namespace DiagonalFamily

attribute [instance] affine integral smooth
variable {p n} [IsIntegral X] (D : DiagonalFamily p n)

abbrev left := D.g ≫ pullback.fst p p
abbrev right := D.g ≫ pullback.snd p p

theorem over_base : D.left ≫ p = D.right ≫ p := by
  rw [left,right,Category.assoc,Category.assoc,pullback.condition]

instance affine_left : IsAffineHom D.left := IsAffineHom.of_comp D.left p
instance affine_right : IsAffineHom D.right := IsAffineHom.of_comp D.right p

variable [Smooth p]

instance smooth_left : Smooth D.left :=
  inferInstanceAs (Smooth (D.g ≫ pullback.fst p p))

instance smooth_right : Smooth D.right :=
  inferInstanceAs (Smooth (D.g ≫ pullback.snd p p))

instance dominant_left : IsDominant D.left := open_dominant_map _
instance dominant_right : IsDominant D.right := open_dominant_map _

variable [CharZero k]

instance normalization_left : IsIso D.left.fromNormalization :=
  normalization_of_section D.left p D.s D.fst

instance normalization_right : IsIso D.right.fromNormalization :=
  normalization_of_section D.right p D.s D.snd

theorem right_geometric [GeometricallyIntegral p] :
    GeometricallyIntegral (D.right ≫ p) :=
  geometric_comp_section p D.right D.s D.snd

end DiagonalFamily

end
end ConjectureE.Ultra
