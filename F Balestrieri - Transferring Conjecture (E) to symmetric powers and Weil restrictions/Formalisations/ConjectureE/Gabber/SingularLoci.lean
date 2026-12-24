import ConjectureE.Gabber.TwistedCandidates
import ConjectureE.Gabber.TwistedFreeLocus

/-! # Reducing the dimension of the singular locus -/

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

namespace Batch
variable (B : Batch z d l)

/-- If one patch for each factor is free for all the other factors and
their union contains the common free locus, the locus still to treat
loses a dimension. -/
theorem improved {V : Fin l → X.Opens}
    (hV : ∀ i, layer ⊤ (B.U i) d ⊆ V i)
    (hc : ∀ t ∈ B.common, ∃ i, t ∈ V i) : Below ⊤ (⨆ i, V i) d := by
  intro t _ hn
  have he : ¬ (∀ i, t ∈ B.U i) :=
    fun ht => hn (Opens.mem_iSup.mpr (hc _ (B.mem_common.mpr ht)))
  obtain ⟨i,hi⟩ := not_forall.mp he
  exact ((B.bound i).improve (hV i)) t trivial (by
    rintro (h|h)
    · exact hi h
    · exact hn (Opens.mem_iSup.mpr ⟨i,h⟩))

theorem patches [NoetherianSpace X] (hh : Below B.common ⊥ l)
    (P : Fin l → X.Opens → Prop)
    (hp : ∀ i (T : Set X), T.Finite → (∀ j, i ≠ j → T ⊆ B.U j) →
      ∃ U, P i U ∧ T ⊆ U) :
    ∃ V : Fin l → X.Opens, (∀ i, P i (V i)) ∧ B.common ≤ ⨆ i, V i ∧
      Below ⊤ (⨆ i, V i) d := by
  let Q := fun i V => P i V ∧ layer ⊤ (B.U i) d ⊆ V
  have hQ (i : Fin l) (T : Set X) (ht : T.Finite) (h : T ⊆ B.common) :
      ∃ V, Q i V ∧ T ⊆ V := by
    obtain ⟨V,hV,e⟩ := hp i _ (ht.union (B.bound i).finite) (by
      intro j hj t h'
      rcases h' with h'|h'
      · exact B.mem_common.mp (h h') j
      · exact B.sep i j hj h')
    exact ⟨V,⟨hV,fun _ ha => e (.inr ha)⟩,fun _ ha => e (.inl ha)⟩
  obtain ⟨V,hV,hc⟩ := hh.cover Q hQ
  have h (t) (ht : t ∈ B.common) := (hc t ht).resolve_left (by simp)
  exact ⟨V,fun i => (hV i).1,fun t ht => Opens.mem_iSup.mpr (h t ht),
    B.improved (fun i => (hV i).2) h⟩

end Batch

variable {k : Type} [Field k] [Infinite k] (p : X ⟶ space k) [LocallyOfFiniteType p]

include p in
theorem enough_start (hp : ProjectiveOver p)
    (z : Representative X n) (hn : 0 < n) (hd : ∀ V W : X.Opens, Below V W d) :
    Enough z d := by
  intro T ht
  haveI := hp.proper _
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  haveI := ht.to_subtype
  obtain ⟨b,j,hj,_⟩ := hp
  obtain ⟨l,hU,hT⟩ := SymmetricPowerCharts.exists_common_affine j (𝟙 X) (fun t : T => t.val)
  obtain ⟨F,m,hc,hm,hF⟩ := coherent_on_affine p z hn hU
  exact ⟨⟨F,m,hc,hm,_,hF⟩,hd _ _,fun t h => hT ⟨t,h⟩⟩

theorem Enough.bundle (h : Enough z 0) : HasBundle z ⊤ := by
  obtain ⟨C,hC,_⟩ := h ∅ Set.finite_empty
  exact ⟨C.sheaf,C.rank,C.pos,Twisted.bundle_of_good
    (hC.zero.trans (Twisted.le_good le_top C.bundle))⟩

end Twist

end
end ConjectureE.Gabber
