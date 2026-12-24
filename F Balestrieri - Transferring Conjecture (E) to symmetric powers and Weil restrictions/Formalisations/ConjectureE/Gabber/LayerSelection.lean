import ConjectureE.Gabber.DimensionLayers

/-! # Choosing local isomorphism loci to cover the common free locus -/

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

open TopologicalSpace
variable [NoetherianSpace X]

theorem Below.cover {d : ℕ} (h : Below V W d)
    (P : Fin d → X.Opens → Prop)
    (hp : ∀ i (T : Set X), T.Finite → T ⊆ V → ∃ U, P i U ∧ T ⊆ U) :
    ∃ U : Fin d → X.Opens, (∀ i, P i (U i)) ∧ ∀ x ∈ V, x ∈ W ∨ ∃ i, x ∈ U i := by
  induction d generalizing W with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun x hx => .inl (h.zero hx)⟩
  | succ d ih =>
    obtain ⟨U,hu,ht⟩ := hp 0 (layer V W d) h.finite (fun _ hx => hx.1)
    obtain ⟨L,hL,hc⟩ := ih (h.improve ht) (fun i => P i.succ) (fun i => hp i.succ)
    refine ⟨Fin.cons U L,?_,fun x hx => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hu
      | succ i => exact hL i
    · rcases hc x hx with (hw|hU)|⟨i,hi⟩
      · exact .inl hw
      · exact .inr ⟨0,hU⟩
      · exact .inr ⟨i.succ,hi⟩

/-- The opens can be chosen independently, with the extra requirement
that their top-dimensional bad points are disjoint. -/
theorem Below.separate {d : ℕ} (C : Type 1) (u : C → X.Opens)
    (hu : ∀ T : Set X, T.Finite → ∃ c, Below ⊤ (u c) (d+1) ∧ T ⊆ u c)
    (T : Set X) (ht : T.Finite) (l : ℕ) :
    ∃ c : Fin l → C, (∀ i, Below ⊤ (u (c i)) (d+1) ∧ T ⊆ u (c i)) ∧
      ∀ i j, i ≠ j → layer ⊤ (u (c i)) d ⊆ u (c j) := by
  induction l generalizing T with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ l ih =>
    obtain ⟨a,ha,hta⟩ := hu T ht
    obtain ⟨c,hc,he⟩ := ih _ (ht.union ha.finite)
    refine ⟨Fin.cons a c,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨ha,hta⟩
      | succ i => exact ⟨(hc i).1,fun _ h => (hc i).2 (.inl h)⟩
    intro i j hj
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hj rfl).elim
    · rename_i j
      exact fun _ h => (hc j).2 (.inr h)
    · rename_i i
      intro x hx
      by_contra hn
      exact hx.2.1 ((hc i).2 (.inr ⟨trivial,hn,hx.2.2⟩))
    · rename_i i j
      exact he i j (fun e => hj (congrArg Fin.succ e))

end Twist

end
end ConjectureE.Gabber
