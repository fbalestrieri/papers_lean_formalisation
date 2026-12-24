import ConjectureE.Gabber.TwistedKernels

/-! # Comparison of affine direct images on overlaps -/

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

variable {F : Twisted z W r} {H : Twisted z V r}
    (e : (H.restrict (inf_le_right : W ⊓ V ≤ V)).Iso (F.restrict inf_le_left))

abbrev overlap (a : Point z V) : Point z (W ⊓ V) :=
  (D.localize a).move (fun t => ⟨D.inside a.P t,(D.localize a).inside t⟩)

abbrev overlapArrow (f : Arrow a b) : Arrow (D.overlap a) (D.overlap b) :=
  (D.restrictArrow f).move (D.overlap a).inside (D.overlap b).inside

/-- On each affine chart use a lattice agreeing with the initial bundle
on the common open. -/
def extendIso : H.Hom ((D.push F ⊤).restrict (le_top : V ≤ ⊤)) where
  app a :=
    { toFun := fun x => e.app (D.overlap a) (H.map (D.into a) x)
      map_add' := fun x y => by rw [(H.cart _).lin.add,map_add]
      map_smul' := fun t x => by
        rw [(H.cart _).lin.smul]
        exact (e.app (D.overlap a)).map_smul ((D.into a).hom t) _ }
  natural {a b} f x := by
    change F.map (D.arrow f) (e.app (D.overlap a) (H.map (D.into a) x)) =
      e.app (D.overlap b) (H.map (D.into b) (H.map f x))
    have he := e.natural (D.overlapArrow f) (H.map (D.into a) x)
    refine he.trans (congrArg (e.app (D.overlap b)) ?_)
    change H.map (D.restrictArrow f) (H.map (D.into a) x) = H.map (D.into b) (H.map f x)
    rw [H.comp,D.into_restrict,H.comp]

theorem extendIso_surj (a : Point z V) (ha : a.P.Inside W) :
    Function.Surjective ((D.extendIso e).app a) := by
  intro x
  obtain ⟨y,rfl⟩ := (e.app (D.overlap a)).surjective x
  refine ⟨H.map (D.back a ha) y,?_⟩
  change e.app (D.overlap a) (H.map (D.into a) (H.map (D.back a ha) y)) = _
  rw [H.comp,D.back_into,H.id]

end PullOpen

end Twist

end
end ConjectureE.Gabber
