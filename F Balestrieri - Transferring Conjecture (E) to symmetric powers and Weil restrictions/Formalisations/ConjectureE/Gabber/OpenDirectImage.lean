import ConjectureE.Gabber.OpenArrows
import ConjectureE.Gabber.CartesianDirectImage

/-! # The direct image along an affine open immersion -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

namespace PullOpen
variable (D : PullOpen W) {a b c : Point z V}

variable (F : Twisted z W r)

def push (V : X.Opens) : Twisted z V r where
  obj a := Direct.along (D.into a).hom (F.obj (D.pt a))
  map f := F.map (D.arrow f)
  cart {a b} f := Direct.cartesian (D.square f.base) (M := F.obj (D.pt a))
    (N := F.obj (D.pt b)) (F.cart (D.arrow f))
  id a x := by rw [D.arrow_id]; exact F.id _ x
  comp f g x := by rw [F.comp,D.arrow_comp]
  weight {a b} f u x := by
    rw [D.arrow_adjust,F.weight]
    change ((D.localize b).P.scalar (res _ (D.into b).base.site u)).val ^ r •
      F.map (D.arrow f) x = (D.into b).hom ((b.P.scalar u).val ^ r) • F.map (D.arrow f) x
    rw [Probe.scalar_res,map_pow]
    rfl

def unit (H : Twisted z V r) (i : W ≤ V) : H.Hom (D.push (H.restrict i) V) where
  app a := (H.cart (D.into a)).lin.linear
  natural {a b} f x := by
    change H.map (D.restrictArrow f) (H.map (D.into a) x) = H.map (D.into b) (H.map f x)
    rw [H.comp,D.into_restrict,H.comp]

theorem unit_bijective (H : Twisted z V r) (i : W ≤ V) (a : Point z V)
    (h : a.P.Inside W) : Function.Bijective ((D.unit H i).app a) := by
  change Function.Bijective (H.map (D.into a))
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨H.map (D.back a h),fun x => ?_,fun x => ?_⟩
  · rw [H.comp,D.into_back,H.id]
  · rw [H.comp,D.back_into,H.id]

def compare (V : X.Opens) (i : W ≤ V) : F.Iso ((D.push F V).restrict i) where
  app a :=
    { toFun := F.map (D.into a)
      map_add' := (F.cart (D.into a)).lin.add
      map_smul' := (F.cart (D.into a)).lin.smul
      invFun := F.map (D.back a a.inside)
      left_inv := fun x => by rw [F.comp,D.into_back,F.id]
      right_inv := fun x => by rw [F.comp,D.back_into,F.id] }
  natural {a b} f x := by
    change F.map (D.restrictArrow f) (F.map (D.into a) x) = F.map (D.into b) (F.map f x)
    rw [F.comp,D.into_restrict,F.comp]

def pushHom {F H : Twisted z W r} (V : X.Opens) (f : F.Hom H) :
    (D.push F V).Hom (D.push H V) where
  app a :=
    { toFun := f.app (D.pt a)
      map_add' := map_add _
      map_smul' := fun t x => (f.app (D.pt a)).map_smul ((D.into a).hom t) x }
  natural g x := f.natural (D.arrow g) x

end PullOpen

end Twist

end
end ConjectureE.Gabber
