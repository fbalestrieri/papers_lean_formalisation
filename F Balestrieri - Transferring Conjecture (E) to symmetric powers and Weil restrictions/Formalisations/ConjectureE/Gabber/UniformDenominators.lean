import ConjectureE.Gabber.ClearMorphisms

/-! # A common source for the sections clearing denominators -/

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
open Twisted
variable {F H J : Twisted z ⊤ r} {m : ℕ}

namespace Twisted

/-- The tensor power of an ordinary line, kept in weight zero. -/
def iterLine (L : Twisted z ⊤ 0) : ℕ → Twisted z ⊤ 0
  | 0 => scalars z ⊤
  | d+1 => (iterLine L d).tensor L

def doubleLine (L : Twisted z ⊤ 0) (d : ℕ) :=
  (L.iterLine d).tensor (L.iterLine d)

theorem iter_bundle {L : Twisted z ⊤ 0} (h : L.Bundle 1) (d : ℕ) :
    (L.iterLine d).Bundle 1 := by
  induction d with
  | zero => exact scalar_bundle _ _
  | succ d ih => exact ih.tensor h

theorem double_bundle {L : Twisted z ⊤ 0} (h : L.Bundle 1) (d : ℕ) :
    (L.doubleLine d).Bundle 1 := (iter_bundle h d).tensor (iter_bundle h d)

end Twisted

namespace Scale
variable (D : Scale z W)

theorem iter_eq (d : ℕ) : (D.power d).line = D.line.iterLine d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg (·.tensor D.line) ih

def iterIso (m d : ℕ) :
    ((D.line.doubleLine d).copies m).Iso
      (((standard z ⊤ m).tensor (D.power d).line).tensor (D.power d).line) := by
  rw [iter_eq]
  exact ((tensor_standard _ m).symm.trans (comm _ _)).trans (assoc _ _ _).symm

variable {k : Type} [Field k] (p : X ⟶ space k) [LocallyOfFiniteType p] [CompactSpace X]
    [IsSeparated p] {K : Twisted z ⊤ 0}

include p in
theorem extend_basis (hd : D.Cuts) (hw : IsAffineOpen W) (hk : K.Coherent)
    (f : (standard z W m).Hom (K.restrict le_top)) (i : V ≤ W)
    (h : ∀ a : Point z W, a.P.Inside V → Function.Bijective (f.app a)) :
    ∃ b : ℕ, ∀ d ≥ b, ∃ g : ((D.line.doubleLine d).copies m).Hom K, g.BijectiveOn V := by
  let L := PullOpen.affine p hw
  let S := standard z ⊤ m
  let v := (L.pushHom ⊤ f).comp (L.unit S le_top)
  obtain ⟨b,hb⟩ := D.clear_large p hd (L.unit K le_top) (L.unit_bijective K le_top) v
    (standard_bundle z ⊤ m).coherent hk
  refine ⟨b,fun d hd' => ?_⟩
  obtain ⟨g,hg⟩ := hb d hd'
  refine ⟨g.comp (D.iterIso m d).hom,fun a ha => ?_⟩
  have hw' : a.P.Inside W := fun t => i (ha t)
  exact (hg a hw' ((h (L.pt a) (ha.restrict (L.inc a.P))).comp
    (L.unit_bijective S le_top a hw'))).comp ((D.iterIso m d).app a).bijective

end Scale

end Twist

end
end ConjectureE.Gabber
