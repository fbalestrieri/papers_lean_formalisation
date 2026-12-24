import ConjectureE.Ultra.AgreementMap

/-! # Smooth affine families of pairs with geometric integrality and agreement -/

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

attribute [local instance] CurveMap.affine_change CurveMap.open_dominant_map

abbrev pairBase (p : X ⟶ space k) := pullback.snd p p ≫ p

include p in
theorem affine_map_to_proper [IsAffine T] (f : T ⟶ X) : IsAffineHom f :=
  IsAffineHom.of_comp f p

/-- A smooth affine family of pairs with geometrically integral
total space and identical point evaluations. -/
structure PairFamily where
  T : Scheme.{0}
  [affine : IsAffine T]
  [integral : IsIntegral T]
  f : T ⟶ pullback p p
  [smooth : Smooth f]
  [geometric : GeometricallyIntegral (f ≫ pairBase p)]
  agree : Agreement p n (f ≫ pullback.fst p p) (f ≫ pullback.snd p p)

attribute [instance] PairFamily.affine PairFamily.integral PairFamily.smooth PairFamily.geometric

variable {p n} [Smooth p] [CharZero k]

def DiagonalFamily.toPair [IsIntegral X] [GeometricallyIntegral p] (D : DiagonalFamily p n) :
    PairFamily p n where
  T := D.T
  f := D.g
  geometric := by rw [pairBase,← Category.assoc]; exact D.right_geometric
  agree := D.agree

namespace DiagonalFamily

variable [IsIntegral X] (D : DiagonalFamily p n) (f : V ⟶ X)
  [Smooth f] [IsIntegral V]

theorem integral_left : IsIntegral (pullback f D.left) :=
  integral_of_geometric_generic (IsPullback.of_hasPullback f D.left).flip
    (generic_geometric_of_normalization p D.left)

theorem integral_right : IsIntegral (pullback f D.right) :=
  integral_of_geometric_generic (IsPullback.of_hasPullback f D.right).flip
    (generic_geometric_of_normalization p D.right)

theorem geometric_source [GeometricallyIntegral (f ≫ p)] :
    GeometricallyIntegral (pullback.snd f D.left ≫ D.right ≫ p) := by
  rw [← D.over_base,← Category.assoc,← pullback.condition,Category.assoc]
  exact geometric_dominant (IsPullback.of_hasPullback f D.left).flip
    (generic_geometric_of_normalization p D.left) (f ≫ p)

end DiagonalFamily

namespace PairFamily
variable (W : PairFamily p n)
instance affine_map : IsAffineHom W.f := affine_map_to_proper (pairBase p) W.f

variable [IsIntegral (pullback p p)] (D : DiagonalFamily (pairBase p) n)

def move : PairFamily p n where
  T := pullback W.f D.left
  affine := by
    haveI : IsAffineHom (pullback.fst W.f D.left) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback W.f D.left).flip
        (inferInstanceAs (IsAffineHom D.left))
    exact isAffine_of_isAffineHom (pullback.fst W.f D.left)
  integral := D.integral_left W.f
  f := pullback.snd W.f D.left ≫ D.right
  geometric := by rw [Category.assoc]; exact D.geometric_source W.f
  agree := by
    let a := pullback.fst W.f D.left
    let b := pullback.snd W.f D.left
    have e : a ≫ W.f = b ≫ D.left := pullback.condition
    have h := W.agree.pull a
    rw [← Category.assoc,← Category.assoc,e] at h
    exact move_pair (b ≫ D.left) (b ≫ D.right) h (D.agree.pull b) (by
      change _ ≫ pairBase p = _ ≫ pairBase p
      rw [Category.assoc b D.left,Category.assoc b D.right,D.over_base])
end PairFamily

end
end ConjectureE.Ultra
