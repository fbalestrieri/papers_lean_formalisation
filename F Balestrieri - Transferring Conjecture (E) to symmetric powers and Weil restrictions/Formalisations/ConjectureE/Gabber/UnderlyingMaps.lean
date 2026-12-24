import ConjectureE.Gabber.ZeroWeight

/-! # Cartesian restriction along arbitrary underlying maps in weight zero -/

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

def baseMap (hr : n ∣ r) (a b : Point z W) (f : a.P.Map b.P) (x : F.obj a) : F.obj b :=
  (F.exists_agrees hr f x).exists.choose

variable (hr : n ∣ r)

theorem baseMap_spec (a b : Point z W) (f : a.P.Map b.P) (x : F.obj a) :
    F.Agrees f x (F.baseMap hr a b f x) := (F.exists_agrees hr f x).exists.choose_spec

theorem baseMap_arrow (g : Arrow a b) : F.baseMap hr a b g.base = F.map g := by
  funext x
  exact F.agrees_unique (F.baseMap_spec hr _ _ _ x) (F.agrees_of_arrow hr g x)

theorem baseMap_post (f : a.P.Map b.P) (l : Arrow b c) (x : F.obj a) :
    F.map l (F.baseMap hr a b f x) = F.baseMap hr a c (f.thenMap l.base) x := by
  refine F.agrees_unique ?_ (F.baseMap_spec hr _ _ _ x)
  intro d i k e
  rw [F.comp]
  exact F.baseMap_spec hr a b f x (l.trans i) k e

theorem baseMap_comp (a b c : Point z W) (f : a.P.Map b.P) (g : b.P.Map c.P)
    (x : F.obj a) :
    F.baseMap hr b c g (F.baseMap hr a b f x) = F.baseMap hr a c (f.thenMap g) x := by
  obtain ⟨S,_,_,_,_,l,e⟩ := Arrow.local_arrow b c g
  apply F.inc_injective c S
  rw [F.baseMap_spec hr b c g _ _ l e,F.baseMap_post,F.baseMap_post]
  rw [e]
  rfl

theorem baseMap_cart (a b : Point z W) (f : a.P.Map b.P) :
    Cartesian f.hom (F.baseMap hr a b f) := by
  obtain ⟨S,_,_,_,_,g,e⟩ := Arrow.local_arrow a b f
  let l := Arrow.inc b S
  have hc : Cartesian (l.hom.comp f.hom) (F.map l ∘ F.baseMap hr a b f) := by
    have eq : F.map l ∘ F.baseMap hr a b f = F.map g :=
      funext fun x => F.baseMap_spec hr a b f x l g e
    have eh : g.hom = l.hom.comp f.hom := congrArg Probe.Map.hom e
    rw [eq,← eh]
    exact F.cart g
  have hl : l.hom.FaithfullyFlat := (RingHom.faithfullyFlat_algebraMap_iff
    (R := b.R) (S := S)).mpr inferInstance
  refine (F.cart l).reflect hl ⟨?_,?_⟩ hc
  · intro x y
    apply F.injective l hl
    rw [(F.cart l).lin.add]
    exact hc.lin.add x y
  · intro t x
    apply F.injective l hl
    rw [(F.cart l).lin.smul]
    exact hc.lin.smul t x

end Twisted

end Twist

end
end ConjectureE.Gabber
