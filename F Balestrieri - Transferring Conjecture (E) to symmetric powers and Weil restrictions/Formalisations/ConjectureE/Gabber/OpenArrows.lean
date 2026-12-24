import ConjectureE.Gabber.PullOpen

/-! # Arrows on affine restrictions of étale probes -/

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
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

namespace PullOpen
variable (D : PullOpen W) {a b c : Point z V}

abbrev localize (a : Point z V) := a.along (D.inc a.P)
abbrev into (a : Point z V) := Arrow.along a (D.inc a.P)

theorem cancel_arrow {f g : Arrow (D.localize a) b}
    (h : (D.into a).trans f = (D.into a).trans g) : f = g :=
  Arrow.cancel (D.into a) (D.cancel (congrArg Arrow.base h)) h

def through (f : Arrow a b) (h : b.P.Inside W) : Arrow (D.localize a) b :=
  (D.into a).between f (D.lift f.base h) (D.inc_lift _ _)

theorem into_through (f : Arrow a b) (h : b.P.Inside W) :
    (D.into a).trans (D.through f h) = f := Arrow.trans_between ..

def back (a : Point z V) (h : a.P.Inside W) : Arrow (D.localize a) a :=
  D.through (Arrow.ident a) h

theorem into_back (a : Point z V) (h : a.P.Inside W) :
    (D.into a).trans (D.back a h) = Arrow.ident a := D.into_through _ _

theorem back_into (a : Point z V) (h : a.P.Inside W) :
    (D.back a h).trans (D.into a) = Arrow.ident (D.localize a) := by
  apply D.cancel_arrow (a := a)
  rw [← Arrow.assoc,D.into_back,Arrow.ident_trans,Arrow.trans_ident]

def restrictArrow (f : Arrow a b) : Arrow (D.localize a) (D.localize b) :=
  D.through (f.trans (D.into b)) (D.inside _)

theorem into_restrict (f : Arrow a b) :
    (D.into a).trans (D.restrictArrow f) = f.trans (D.into b) :=
  D.into_through _ _

theorem restrict_id (a : Point z V) :
    D.restrictArrow (Arrow.ident a) = Arrow.ident (D.localize a) := by
  apply D.cancel_arrow (a := a)
  rw [D.into_restrict,Arrow.ident_trans,Arrow.trans_ident]

theorem restrict_comp (f : Arrow a b) (g : Arrow b c) :
    (D.restrictArrow f).trans (D.restrictArrow g) = D.restrictArrow (f.trans g) := by
  apply D.cancel_arrow (a := a)
  rw [← Arrow.assoc,D.into_restrict,Arrow.assoc,D.into_restrict,← Arrow.assoc,D.into_restrict]

theorem restrict_adjust (f : Arrow a b) (u : Sec (μ X n) b.P.test) :
    D.restrictArrow (f.adjust u) =
      (D.restrictArrow f).adjust (res _ (D.into b).base.site u) := by
  apply D.cancel_arrow (a := a)
  rw [D.into_restrict,Arrow.adjust_trans,Arrow.trans_adjust,D.into_restrict]

abbrev pt (a : Point z V) : Point z W := (D.localize a).move (D.inside _)

abbrev arrow (f : Arrow a b) : Arrow (D.pt a) (D.pt b) :=
  (D.restrictArrow f).move (D.inside _) (D.inside _)

theorem arrow_id (a : Point z V) : D.arrow (Arrow.ident a) = Arrow.ident (D.pt a) :=
  congrArg (fun f => Arrow.move f (D.inside a.P) (D.inside a.P)) (D.restrict_id a)

theorem arrow_comp (f : Arrow a b) (g : Arrow b c) :
    (D.arrow f).trans (D.arrow g) = D.arrow (f.trans g) :=
  congrArg (fun t => Arrow.move t (D.inside a.P) (D.inside c.P)) (D.restrict_comp f g)

theorem arrow_adjust (f : Arrow a b) (u : Sec (μ X n) b.P.test) :
    D.arrow (f.adjust u) = (D.arrow f).adjust (res _ (D.into b).base.site u) :=
  congrArg (fun t => Arrow.move t (D.inside a.P) (D.inside b.P)) (D.restrict_adjust f u)

end PullOpen

end Twist

end
end ConjectureE.Gabber
