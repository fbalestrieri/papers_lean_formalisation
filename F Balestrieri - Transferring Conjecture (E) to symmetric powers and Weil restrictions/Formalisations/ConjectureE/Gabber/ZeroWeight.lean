import ConjectureE.Gabber.TwistedModules
import ConjectureE.Gabber.ArrowSquares

/-! # Forgetting the lift for weights divisible by the order -/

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

/-- Agreement after any further refinement on which the map of affine
tests lifts to an arrow between the chosen primitives. -/
def Agrees (f : a.P.Map b.P) (x : F.obj a) (y : F.obj b) : Prop :=
  ∀ {c : Point z W} (l : Arrow b c) (k : Arrow a c),
    k.base = f.thenMap l.base → F.map l y = F.map k x

theorem agrees_unique {f : a.P.Map b.P} {x : F.obj a} {y y' : F.obj b}
    (h : F.Agrees f x y) (h' : F.Agrees f x y') : y = y' := by
  obtain ⟨S,_,_,_,_,g,e⟩ := Arrow.local_arrow a b f
  exact F.inc_injective b S ((h _ g e).trans (h' _ g e).symm)

theorem agrees_of_arrow (hr : n ∣ r) (g : Arrow a b) (x : F.obj a) :
    F.Agrees g.base x (F.map g x) := by
  intro c l k e
  rw [F.comp,F.independent hr (g.trans l) k e.symm]

theorem agrees_of_cover (hr : n ∣ r) {f : a.P.Map b.P} {x : F.obj a} {y : F.obj b}
    [Algebra b.R S] [Algebra.Etale b.R S] [Module.FaithfullyFlat b.R S]
    (g : Arrow a (b.refine S)) (e : g.base = f.thenMap (b.P.inc S))
    (h : F.map (Arrow.inc b S) y = F.map g x) : F.Agrees f x y := by
  intro c l k he
  obtain ⟨T,_,_,_,_,u,hu⟩ := l.square S
  apply F.inc_injective c T
  rw [F.comp,← hu,← F.comp,h,F.comp,F.comp]
  apply congrFun
  apply F.independent hr
  have eq : (b.P.inc S).thenMap u.base = l.base.thenMap (c.P.inc T) :=
    congrArg Arrow.base hu
  change g.base.thenMap u.base = k.base.thenMap (c.P.inc T)
  rw [e,he]
  exact congrArg f.thenMap eq

theorem descends (hr : n ∣ r) [Algebra b.R S] [Algebra.Etale b.R S]
    [Module.FaithfullyFlat b.R S] (g : Arrow a (b.refine S)) (f : a.P.Map b.P)
    (e : g.base = f.thenMap (b.P.inc S)) (x : F.obj a) :
    ∃! y, F.map (Arrow.inc b S) y = F.map g x := by
  let T := Cech.Pair b.R S
  haveI : Algebra.Etale b.R T := Algebra.Etale.comp b.R S _
  let i := Arrow.restrict b (Cech.first b.R S)
  let j := Arrow.restrict b (Cech.second b.R S)
  have he : (Arrow.inc b S).trans i = (Arrow.inc b S).trans j :=
    (Arrow.inc_restrict _).trans (Arrow.inc_restrict _).symm
  refine Cech.equalizer (R := b.R) (S := S) (P := F.obj (b.refine T))
    (F.cart (Arrow.inc b S)) (F.cart i).lin (F.cart j)
    (fun m => by rw [F.comp,F.comp,he]) _ ?_
  rw [F.comp,F.comp]
  apply congrFun
  apply F.independent hr
  change g.base.thenMap i.base = g.base.thenMap j.base
  rw [e]
  exact congrArg f.thenMap (congrArg Arrow.base he)

theorem exists_agrees (hr : n ∣ r) (f : a.P.Map b.P) (x : F.obj a) :
    ∃! y, F.Agrees f x y := by
  obtain ⟨S,_,_,_,_,g,e⟩ := Arrow.local_arrow a b f
  obtain ⟨y,hy,_⟩ := F.descends hr g f e x
  have h : F.Agrees f x y := F.agrees_of_cover hr g e hy
  exact ⟨y,h,fun _ h' => F.agrees_unique h' h⟩

end Twisted

end Twist

end
end ConjectureE.Gabber
