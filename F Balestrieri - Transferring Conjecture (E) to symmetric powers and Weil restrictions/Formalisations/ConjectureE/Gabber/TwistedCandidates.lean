import ConjectureE.Gabber.LayerSelection

/-! # Simultaneously controlling ranks and singular loci -/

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
variable {d m l : ℕ}

/-- The opens here are allowed to be smaller than the full locally free loci. -/
structure Candidate (z : Representative X n) where
  sheaf : Twisted z ⊤ 1
  rank : ℕ
  coherent : sheaf.Coherent
  pos : 0 < rank
  locus : X.Opens
  bundle : (sheaf.restrict (le_top : locus ≤ ⊤)).Bundle rank

def Enough (z : Representative X n) (d : ℕ) : Prop :=
  ∀ T : Set X, T.Finite → ∃ C : Candidate z, Below ⊤ C.locus d ∧ T ⊆ C.locus

/-- A tuple of twisted modules with disjoint highest-dimensional strata
of the complements of their respective locally free opens. -/
structure Batch (z : Representative X n) (d l : ℕ) where
  F : Fin l → Twisted z ⊤ 1
  rank : ℕ
  pos : 0 < rank
  coherent : ∀ i, (F i).Coherent
  U : Fin l → X.Opens
  bundle : ∀ i, ((F i).restrict (le_top : U i ≤ ⊤)).Bundle rank
  bound : ∀ i, Below ⊤ (U i) (d+1)
  sep : ∀ i j, i ≠ j → layer ⊤ (U i) d ⊆ U j

namespace Batch
variable (B : Batch z d l)

def common : X.Opens := ⟨⋂ i, (B.U i : Set X),isOpen_iInter_of_finite fun i => (B.U i).isOpen⟩

theorem mem_common {x : X} : x ∈ B.common ↔ ∀ i, x ∈ B.U i := by
  exact Set.mem_iInter

theorem choose [NoetherianSpace X] (h : Enough z (d+1)) (l : ℕ)
    (T : Set X) (ht : T.Finite) : ∃ B : Batch z d l, T ⊆ B.common := by
  obtain ⟨c,hc,he⟩ := Below.separate (Candidate z) Candidate.locus h T ht l
  let m := ∏ i, (c i).rank
  have hm : 0 < m := Finset.prod_pos fun i _ => (c i).pos
  have hd (i : Fin l) : (c i).rank ∣ m :=
    Finset.dvd_prod_of_mem (fun j => (c j).rank) (Finset.mem_univ _)
  let t (i : Fin l) := m / (c i).rank
  have hr (i : Fin l) : t i * (c i).rank = m := Nat.div_mul_cancel (hd i)
  let B : Batch z d l :=
    { F := fun i => (c i).sheaf.copies (t i)
      rank := m
      pos := hm
      coherent := fun i => (c i).coherent.copies _
      U := fun i => (c i).locus
      bundle := fun i => (hr i) ▸ (c i).bundle.copies (t i)
      bound := fun i => (hc i).1
      sep := he }
  exact ⟨B,fun _ hx => B.mem_common.mpr fun i => (hc i).2 hx⟩

end Batch

end Twist

end
end ConjectureE.Gabber
