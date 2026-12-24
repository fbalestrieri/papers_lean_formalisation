import ConjectureE.Gabber.PrincipalCuts

/-! # Pasting twisted modules using a natural isomorphism on the overlap -/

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

open OpenPair
variable {U : X.Opens}

namespace Cut
variable (D : Cut z W U) (E : Cut z W V) {F : Twisted z U r} {H : Twisted z V r}
    (e : (F.restrict (show U ⊓ V ≤ U from inf_le_left)).Iso (H.restrict inf_le_right))

def datum (a : Point z W) : Datum (D.x a) (E.x a) where
  M := F.obj (D.pt a)
  N := H.obj (E.pt a)
  P := (H.restrict (show U ⊓ V ≤ V from inf_le_right)).obj ((D.inter E).pt a)
  left m := e.app _ (F.map (D.first E a) m)
  right := H.map (D.second E a)
  lc := (Cartesian.of_equiv (e.app ((D.inter E).pt a))).comp (F.cart (D.first E a))
  rc := H.cart (D.second E a)

theorem agree (f : Arrow a b) (p : (D.datum E e a).glue) :
    (D.datum E e b).left (F.map (D.map f) ((D.datum E e a).first p)) =
      (D.datum E e b).right (H.map (E.map f) ((D.datum E e a).second p)) := by
  let i := (D.inter E).map f
  let u := (D.datum E e a).first p
  let v := (D.datum E e a).second p
  change e.app _ (F.map (D.first E b) (F.map (D.map f) u)) =
    H.map (D.second E b) (H.map (E.map f) v)
  rw [F.comp,H.comp,D.first_square,D.second_square,← F.comp,← H.comp]
  exact (e.natural i (F.map (D.first E a) u)).symm.trans
    (congrArg (H.map (i.grow inf_le_right)) ((D.datum E e a).agree p))

def transition (f : Arrow a b) (p : (D.datum E e a).glue) : (D.datum E e b).glue :=
  (D.datum E e b).mkPair _ _ (D.agree E e f p)

theorem left_apply (f : Arrow a b) (p : (D.datum E e a).glue) :
    (D.datum E e b).first (D.transition E e f p) =
      F.map (D.map f) ((D.datum E e a).first p) := rfl

theorem right_apply (f : Arrow a b) (p : (D.datum E e a).glue) :
    (D.datum E e b).second (D.transition E e f p) =
      H.map (E.map f) ((D.datum E e a).second p) := rfl

theorem transition_cart (h : ∀ a, IsUnit (D.x a + E.x a)) (f : Arrow a b) :
    Cartesian f.hom (D.transition E e f) :=
  Datum.cartesian (D := D.datum E e a) (E := D.datum E e b) (h b) (ex := D.nat f) (ey := E.nat f)
    (a := F.map (D.map f)) (b := H.map (E.map f))
    (F.cart (D.map f)) (H.cart (E.map f)) (D.left_apply E e f) (D.right_apply E e f)

end Cut

end Twist

end
end ConjectureE.Gabber
