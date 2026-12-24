import ConjectureE.Gabber.TwistedLine

/-! # Local twisted lines after a finite free extension -/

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

def HasBundle (z : Representative X n) (W : X.Opens) : Prop :=
  ∃ (F : Twisted z W 1) (m : ℕ), 0 < m ∧ F.Bundle m

theorem HasBundle.restrict (h : HasBundle z W) (i : V ≤ W) : HasBundle z V := by
  obtain ⟨F,m,hm,hF⟩ := h
  exact ⟨F.restrict i,m,hm,hF.restrict i⟩

abbrev pullRep (f : Y ⟶ X) (z : Representative X n) : Representative Y n :=
  pullGlobal f (rootsSecond n f) z

theorem local_lines [Nontrivial R] (z : Representative (space R) n) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), Nontrivial B ∧
      Module.Finite R B ∧ Module.Free R B ∧
      ∀ t : space B, ∃ U : (space B).Opens, t ∈ U ∧
        ∃ F : Twisted (pullRep (spec (algebraMap R B)) z) U 1, F.Bundle 1 := by
  obtain ⟨B,hB,hA,hN,hF,hL,hu⟩ := affine_cover (classOf.{0} z)
  refine ⟨B,hB,hA,hN,hF,hL,fun t => ?_⟩
  obtain ⟨U,ht,hU⟩ := hu t
  rw [roots_class] at hU
  exact ⟨U,ht,Primitive.line _ U hU 1⟩

end Twist

end
end ConjectureE.Gabber
