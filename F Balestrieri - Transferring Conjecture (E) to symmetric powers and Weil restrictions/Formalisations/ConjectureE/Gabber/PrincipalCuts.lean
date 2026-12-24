import ConjectureE.Gabber.LocalizeArrows

/-! # Principal opens inside the twisted étale site -/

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

open OpenPair
variable {U : X.Opens}

/-- A natural choice of a principal subopen in every test. -/
structure Cut (z : Representative X n) (W U : X.Opens) where
  x : ∀ a : Point z W, a.R
  nat : ∀ {a b : Point z W} (f : Arrow a b), f.hom (x a) = x b
  inside : ∀ a : Point z W, (a.away (x a)).P.Inside U

namespace Cut

variable (D : Cut z W U) (E : Cut z W V)

def pt (a : Point z W) := (a.away (D.x a)).move (D.inside a)
def map (f : Arrow a b) : Arrow (D.pt a) (D.pt b) :=
  (f.away (D.nat f)).move (D.inside a) (D.inside b)

theorem map_id (a : Point z W) : D.map (Arrow.ident a) = Arrow.ident (D.pt a) :=
  congrArg (fun g : Arrow (a.away (D.x a)) (a.away (D.x a)) =>
    g.move (D.inside a) (D.inside a)) (Arrow.away_ident a (D.x a))

theorem map_trans (f : Arrow a b) (g : Arrow b c) :
    (D.map f).trans (D.map g) = D.map (f.trans g) :=
  congrArg (fun i : Arrow (a.away (D.x a)) (c.away (D.x c)) =>
    i.move (D.inside a) (D.inside c)) (Arrow.away_trans f g (D.nat f) (D.nat g))

theorem map_adjust (f : Arrow a b) (u : Sec (μ X n) b.P.test) :
    D.map (f.adjust u) = (D.map f).adjust (res _ (Arrow.toAway b (D.x b)).base.site u) :=
  congrArg (fun i : Arrow (a.away (D.x a)) (b.away (D.x b)) =>
    i.move (D.inside a) (D.inside b)) (Arrow.away_adjust f (D.nat f) u)

def inter : Cut z W (U ⊓ V) where
  x a := D.x a * E.x a
  nat f := by rw [map_mul,D.nat,E.nat]
  inside a := by
    have h := Probe.Inside.restrict (D.inside a)
      (Arrow.restrict a (fst (D.x a) (E.x a))).base
    have k := Probe.Inside.restrict (E.inside a)
      (Arrow.restrict a (snd (D.x a) (E.x a))).base
    exact fun t => ⟨h t,k t⟩

def first (a : Point z W) :
    Arrow (D.pt a) (((D.inter E).pt a).grow (show U ⊓ V ≤ U from inf_le_left)) :=
  (Arrow.restrict a (fst (D.x a) (E.x a))).move (D.inside a)
    (fun t => ((D.inter E).inside a t).1)

def second (a : Point z W) :
    Arrow (E.pt a) (((D.inter E).pt a).grow (show U ⊓ V ≤ V from inf_le_right)) :=
  (Arrow.restrict a (snd (D.x a) (E.x a))).move (E.inside a)
    (fun t => ((D.inter E).inside a t).2)

theorem first_square (f : Arrow a b) :
    (D.map f).trans (D.first E b) =
      (D.first E a).trans (((D.inter E).map f).grow inf_le_left) :=
  congrArg (fun i : Arrow (a.away (D.x a)) (b.away ((D.inter E).x b)) =>
    i.move (D.inside a) (fun t => ((D.inter E).inside b t).1))
    (Arrow.square_away f (D.nat f) ((D.inter E).nat f) (fst (D.x a) (E.x a)) (fst (D.x b) (E.x b)))

theorem second_square (f : Arrow a b) :
    (E.map f).trans (D.second E b) =
      (D.second E a).trans (((D.inter E).map f).grow inf_le_right) :=
  congrArg (fun i : Arrow (a.away (E.x a)) (b.away ((D.inter E).x b)) =>
    i.move (E.inside a) (fun t => ((D.inter E).inside b t).2))
    (Arrow.square_away f (E.nat f) ((D.inter E).nat f) (snd (D.x a) (E.x a)) (snd (D.x b) (E.x b)))

end Cut

end Twist

end
end ConjectureE.Gabber
