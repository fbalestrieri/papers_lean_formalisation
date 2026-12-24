import ConjectureE.Gabber.MatchingTwists
import ConjectureE.Gabber.PastingMaps

/-! # Localising arrows of the twisted étale site -/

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

def Point.move (a : Point z W) (h : a.P.Inside U) : Point z U :=
  ⟨a.P,h,a.prim,a.eqn⟩

def Arrow.move (f : Arrow a b) (h : a.P.Inside U) (k : b.P.Inside U) :
    Arrow (a.move h) (b.move k) := ⟨f.base,f.lift,f.eqn⟩

abbrev Point.away (a : Point z W) (x : a.R) := a.refine (Left x)

abbrev Arrow.toAway (a : Point z W) (x : a.R) : Arrow a (a.away x) :=
  Arrow.inc a (Left x)

namespace Arrow

variable {x : a.R} {y : b.R} {u : c.R}

def away (f : Arrow a b) (e : f.hom x = y) : Arrow (a.away x) (b.away y) :=
  f.baseChange (OpenPair.change f.hom e) (change_comp f.hom e)

theorem toAway_away (f : Arrow a b) (e : f.hom x = y) :
    (toAway a x).trans (f.away e) = f.trans (toAway b y) := baseChange_eq _ _ _

theorem away_ident (a : Point z W) (x : a.R) :
    (ident a).away (y := x) (x := x) rfl = ident (a.away x) := by
  apply cancel (toAway a x)
  · apply Probe.Map.ext
    apply IsLocalization.ringHom_ext (S := Left x) (Submonoid.powers x)
    exact change_comp _ (show (ident a).hom x = x from rfl)
  · rw [toAway_away,ident_trans,trans_ident]

theorem away_trans (f : Arrow a b) (g : Arrow b c) (e : f.hom x = y) (h : g.hom y = u) :
    (f.away e).trans (g.away h) = (f.trans g).away ((congrArg g.hom e).trans h) := by
  apply cancel (toAway a x)
  · apply Probe.Map.ext
    apply IsLocalization.ringHom_ext (S := Left x) (Submonoid.powers x)
    change ((OpenPair.change g.hom h).comp (OpenPair.change f.hom e)).comp
      (algebraMap a.R (Left x)) = (OpenPair.change (f.trans g).hom ((congrArg g.hom e).trans h)).comp (algebraMap a.R (Left x))
    rw [RingHom.comp_assoc,change_comp,← RingHom.comp_assoc,change_comp,change_comp]
    rfl
  · rw [← assoc,toAway_away,assoc,toAway_away,← assoc,toAway_away]

theorem away_adjust (f : Arrow a b) (e : f.hom x = y) (t : Sec (μ X n) b.P.test) :
    (f.adjust t).away (x := x) (y := y) e =
      (f.away e).adjust (res _ (toAway b y).base.site t) := by
  refine cancel (toAway a x) rfl ?_
  rw [toAway_away,adjust_trans,trans_adjust,toAway_away]

theorem square_away (f : Arrow a b) (e : f.hom x = y) {r : a.R} {s : b.R}
    (h : f.hom r = s) (i : Left x →ₐ[a.R] Left r) (j : Left y →ₐ[b.R] Left s) :
    (f.away e).trans (restrict b j) = (restrict a i).trans (f.away h) := by
  apply cancel (toAway a x)
  · apply Probe.Map.ext
    apply IsLocalization.ringHom_ext (S := Left x) (Submonoid.powers x)
    change (j.toRingHom.comp (OpenPair.change f.hom e)).comp (algebraMap a.R (Left x)) =
      ((OpenPair.change f.hom h).comp i.toRingHom).comp (algebraMap a.R (Left x))
    rw [RingHom.comp_assoc,change_comp,← RingHom.comp_assoc]
    have ej : j.toRingHom.comp (algebraMap b.R (Left y)) = algebraMap b.R (Left s) :=
      j.comp_algebraMap
    have ei : i.toRingHom.comp (algebraMap a.R (Left x)) = algebraMap a.R (Left r) :=
      i.comp_algebraMap
    rw [ej,RingHom.comp_assoc,ei,change_comp]
  · rw [← assoc,toAway_away,assoc,← assoc (toAway a x)]
    exact (congrArg (trans f) (inc_restrict j)).trans
      ((congrArg (fun l => l.trans (f.away h)) (inc_restrict i)).trans (toAway_away f h)).symm

end Arrow

end Twist

end
end ConjectureE.Gabber
