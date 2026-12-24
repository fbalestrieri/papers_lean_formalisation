import ConjectureE.Gabber.BasisNearPoints
import ConjectureE.Gabber.TensorList

/-! # Maps onto a twisted tensor product from sections of the other factors -/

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
variable {F H J : Twisted z W r} {m : ℕ}

open scoped TensorProduct
variable {s : ℕ} {K : Twisted z W s} (U : Window W) (E : K.Ordinary U.P)
  (e : (F.tensor K).Iso H)

def fromSections (w : Fin m → E.obj) : (F.copies m).Hom H where
  app a := (e.app a).toLinearMap.comp (tensorList a.R (F.obj a)
    (fun j => E.inc a (U.toPoint a) (w j)))
  natural {a b} f x := by
    change H.map f (e.app a (tensorList a.R (F.obj a)
        (fun j => E.inc a (U.toPoint a) (w j)) x)) =
      e.app b (tensorList b.R (F.obj b) (fun j => E.inc b (U.toPoint b) (w j))
        (fun j => F.map f (x j)))
    rw [e.natural,tensorList_apply,tensorList_apply]
    apply congrArg (e.app b)
    letI := Module.compHom ((F.tensor K).obj b).obj f.hom
    erw [show (F.tensor K).map f = ⇑((F.tensor K).cart f).lin.linear from rfl,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (F.tensor K).map f (x j ⊗ₜ[a.R] E.inc a (U.toPoint a) (w j)) = _
    rw [tensor_tmul,E.natural,U.point_comp]

theorem fromSections_bijective (w : Fin m → E.obj) (a : Point z W)
    (b : Module.Basis (Fin m) a.R (K.obj a)) (h : ∀ j, b j = E.inc a (U.toPoint a) (w j)) :
    Function.Bijective ((fromSections U E e w).app a) := by
  have he := tensorList_bijective a.R (F.obj a) b
  rw [funext h] at he
  exact (e.app a).bijective.comp he

include e in
theorem local_map [IsNoetherianRing U.R] (hf : K.Coherent) (i : V ≤ W)
    (hb : (K.restrict i).Bundle m) (hs : n ∣ s) {T : Set X} (ht : T.Finite) (hv : T ⊆ V) :
    ∃ (L : X.Opens) (f : (F.copies m).Hom H), T ⊆ L ∧ L ≤ V ∧
      ∀ a : Point z W, a.P.Inside L → Function.Bijective (f.app a) := by
  obtain ⟨D⟩ := K.ordinary hs U.P U.inside
  obtain ⟨w,L,hL,hV,h⟩ := D.choose_basis U hf i hb ht hv
  refine ⟨L,fromSections U D e w,hL,hV,fun a ha => ?_⟩
  obtain ⟨b,hb⟩ := h a ha
  exact fromSections_bijective U D e w a b hb

end Twisted

end Twist

end
end ConjectureE.Gabber
