import ConjectureE.Gabber.OrdinaryChange
import ConjectureE.Gabber.WindowBasic

/-! # Choosing generators that are a basis near a finite set -/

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
namespace Ordinary
variable {P Q : Probe X}

variable (U : Window W) (E : F.Ordinary U.P)

theorem choose_basis [IsNoetherianRing U.R] (hf : F.Coherent) (i : V ≤ W)
    (hb : (F.restrict i).Bundle m) {T : Set X} (ht : T.Finite) (hv : T ⊆ V) :
    ∃ (w : Fin m → E.obj) (L : X.Opens), T ⊆ L ∧ L ≤ V ∧
      ∀ a : Point z W, a.P.Inside L → ∃ b : Module.Basis (Fin m) a.R (F.obj a),
        ∀ j, b j = E.inc a (U.toPoint a) (w j) := by
  obtain ⟨y,hy,he⟩ := U.shrink ht hv
  let A := OpenPair.Left y
  let D := U.P.refine A
  have hd : D.Inside V := fun t => he (U.in_basic y t)
  obtain ⟨K,u,hu⟩ := E.change (U.P.inc A) i
  obtain ⟨hF,hP,hR⟩ := K.bundle hd hb
  haveI : Module.Finite U.R E.obj := E.finite U.inside hf
  haveI := Module.finitePresentation_of_finite U.R E.obj
  haveI : Module.Finite A K.obj := hF
  haveI : Module.Projective A K.obj := hP
  obtain ⟨x,hx,⟨b⟩⟩ := Selected.spread (M := E.obj) (N := K.obj)
    (U.support_finite ht) hy (u := u) hu (m := m) hR
  obtain ⟨w,hw⟩ := Selected.elements b
  refine ⟨w,U.basic x ⊓ V,fun t h => ⟨U.subset_basic (hv.trans i) hx h,hv h⟩,
    inf_le_right,fun a ha => ?_⟩
  exact hw (E.cart a (U.toPoint a)) (U.unit_of_inside (x := x) (U.toPoint a)
    (fun t => (ha t).1))

end Ordinary

end Twisted

end Twist

end
end ConjectureE.Gabber
