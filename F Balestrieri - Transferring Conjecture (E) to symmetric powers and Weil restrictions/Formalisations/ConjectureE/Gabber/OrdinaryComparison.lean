import ConjectureE.Gabber.OrdinaryTensor

/-! # Uniqueness of the ordinary module underlying a twisted bundle -/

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

namespace Twisted
variable (F : Twisted z W r)

open scoped TensorProduct
variable {s t m l : ℕ} (H : Twisted z W s) (J : Twisted z W t)

namespace Ordinary
variable {F H J} {U : Probe X}

theorem underlying (E : F.Ordinary U) (hr : n ∣ r)
    (a b : Point z W) (f : U.Map a.P) (g : a.P.Map b.P) (x : E.obj) :
    F.baseMap hr a b g (E.inc a f x) = E.inc b (f.thenMap g) x := by
  refine F.agrees_unique (F.baseMap_spec hr _ _ _ _) ?_
  intro c i j h
  rw [E.natural,E.natural,h]
  rfl

def solution (E : F.Ordinary U) (hr : n ∣ r) (h : U.Inside W) :
    (F.family hr U h).Solution where
  obj := E.obj
  inc m := E.inc (Mark.pt m h) (Mark.inc m)
  cart m := E.cart (Mark.pt m h) (Mark.inc m)
  natural m l f x := by
    change F.baseMap hr (Mark.pt m h) (Mark.pt l h) (Mark.change m l f)
      (E.inc (Mark.pt m h) (Mark.inc m) x) = E.inc (Mark.pt l h) (Mark.inc l) x
    rw [E.underlying,Mark.inc_change]

theorem unique (E K : F.Ordinary U) (hr : n ∣ r) (h : U.Inside W) :
    Nonempty (E.obj ≃ₗ[U.R] K.obj) := by
  obtain ⟨S,_,_,_,_,⟨s⟩⟩ := Mark.cover z U
  let L := E.solution hr h
  let M := K.solution hr h
  obtain ⟨u,hu,_⟩ := M.compare (S := S) (L := E.obj) (σ := RingHom.id U.R) s
    L.inc (L.cart (A := S) s) L.natural
  exact ⟨hu.idEquiv⟩

theorem free (E : F.Ordinary U) (h : U.Inside W) (hb : F.HasBasis m) :
    Module.Free U.R E.obj := by
  obtain ⟨e⟩ := hb
  obtain ⟨v⟩ := (((scal z W U).copies m).unique (E.transport e) (dvd_zero n) h)
  exact Module.Free.of_equiv (show (Fin m → U.R) ≃ₗ[U.R] E.obj from v)

end Ordinary

end Twisted

end Twist

end
end ConjectureE.Gabber
