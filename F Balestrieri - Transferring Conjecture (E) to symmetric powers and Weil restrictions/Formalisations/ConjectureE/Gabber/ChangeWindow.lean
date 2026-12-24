import ConjectureE.Gabber.ChangeOfProbes
import ConjectureE.Gabber.FiniteFreeBundle

/-! # Evaluating a twisted sheaf from an affine open on the original scheme -/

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

open scoped TensorProduct
variable {k : Type} [Field k] [Infinite k] (p : X ⟶ space k) [LocallyOfFiniteType p]
variable {m l : ℕ}

namespace Window
variable (U : Window W)

def change (a : Point z W) : Change U.P.map a.P where
  target := {
    R := a.R
    map := spec (U.toPoint a).hom
    et := etale_arrow (U.toPoint a).site }
  hom := RingHom.id _
  square := by
    change spec (RingHom.id a.R) ≫ a.P.map = spec (U.toPoint a).hom ≫ U.P.map
    rw [show spec (RingHom.id a.R) = 𝟙 _ from Spec.map_id _,Category.id_comp]
    exact (U.toPoint a).comm.symm

abbrev pt (a : Point z W) := Change.pt a (U.change a)

def changeMap (f : Arrow a b) : (U.change a).target.Map (U.change b).target where
  hom := f.hom
  comm := by
    change spec f.hom ≫ spec (U.toPoint a).hom = spec (U.toPoint b).hom
    rw [spec_comp]
    exact congrArg spec (congrArg Probe.Map.hom (U.point_comp f))

def changeArrow (f : Arrow a b) : Arrow (U.pt a) (U.pt b) :=
  Change.arrow (U.change a) (U.change b) f (U.changeMap f) rfl

theorem change_id (a : Point z W) :
    U.changeArrow (Arrow.ident a) = Arrow.ident (U.pt a) :=
  Arrow.ext (Probe.Map.ext rfl) (map_zero ((U.change a).chain n).zero)

theorem change_comp (f : Arrow a b) (g : Arrow b c) :
    (U.changeArrow f).trans (U.changeArrow g) = U.changeArrow (f.trans g) := by
  apply Change.arrow_trans
  exact Probe.Map.ext rfl

variable (F : Twisted (pullRep U.P.map z) ⊤ r)

def onWindow : Twisted z W r where
  obj a := F.obj (U.pt a)
  map f := F.map (U.changeArrow f)
  cart f := F.cart (U.changeArrow f)
  id a x := by rw [U.change_id]; exact F.id _ x
  comp f g x := by rw [F.comp,U.change_comp]
  weight {a b} f u x := by
    have e : U.changeArrow (f.adjust u) =
        (U.changeArrow f).adjust (((U.change b).chain n).coeff u) :=
      Change.arrow_adjust (U.change a) (U.change b) f (U.changeMap f) rfl u
    rw [e,F.weight]
    change (((U.change b).target.scalar (((U.change b).chain n).coeff u)).val ^ r) •
      F.map (U.changeArrow f) x = _
    rw [Change.scalar]
    rfl

theorem onWindow_bundle (h : F.Bundle m) : (U.onWindow F).Bundle m :=
  ⟨fun a => h.finite (U.pt a),fun a => h.proj (U.pt a),fun a => h.rank (U.pt a)⟩

theorem has_bundle (h : HasBundle (pullRep U.P.map z) ⊤) : HasBundle z W := by
  obtain ⟨E,i,hi,hE⟩ := h
  exact ⟨U.onWindow E,i,hi,U.onWindow_bundle E hE⟩

end Window

end Twist

end
end ConjectureE.Gabber
