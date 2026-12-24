import ConjectureE.Gabber.TwistedSums
import ConjectureE.Gabber.SingularLoci

/-! # Improving coherent modules by the kernel of a sum of maps -/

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
variable (B : Batch z d (l+1)) (e : n ∣ l)

abbrev target := (Twisted.tensorAll B.F).weightOne e

/-- The i-th summand of the map onto the tensor product. -/
structure Patch (i : Fin (l+1)) (V : X.Opens) where
  source : Twisted z ⊤ 1
  coherent : source.Coherent
  bundle : (source.restrict (le_top : B.U i ≤ ⊤)).Bundle (B.rank^l * B.rank)
  contained : ∀ j, i ≠ j → V ≤ B.U j
  map : source.Hom (B.target e)
  iso : map.BijectiveOn V

def Patches : Prop :=
  ∀ i (T : Set X), T.Finite → (∀ j, i ≠ j → T ⊆ B.U j) →
    ∃ V, Nonempty (B.Patch e i V) ∧ T ⊆ V

variable {k : Type} [Field k] (p : X ⟶ space k) [LocallyOfFiniteType p]

include p in
theorem improve [NoetherianSpace X] (hl : 0 < l) (hh : Below B.common ⊥ (l+1))
    (h : B.Patches e) :
    ∃ C : Candidate z, Below ⊤ C.locus d ∧ B.common ≤ C.locus := by
  obtain ⟨V,hV,hc,he⟩ := B.patches hh (fun i V => Nonempty (B.Patch e i V)) h
  let L : ∀ i, B.Patch e i (V i) := fun i => (hV i).some
  let f := fun i => (L i).map
  let K := (Twisted.total f).kernel
  have hf : K.Coherent := Twisted.Coherent.total_kernel f p (fun i => (L i).coherent)
  let r := l*(B.rank^l*B.rank)
  have hr : 0 < r := Nat.mul_pos hl (Nat.mul_pos (pow_pos B.pos _) B.pos)
  have hb (i : Fin (l+1)) : (K.restrict (le_top : V i ≤ ⊤)).Bundle r :=
    Twisted.kernel_bundle f i (L i).iso
      (fun j hj => (L j).bundle.restrict ((L i).contained j hj))
  have hg : (⨆ i, V i) ≤ K.good r := iSup_le fun i => Twisted.le_good le_top (hb i)
  exact ⟨⟨K,r,hf,hr,_,Twisted.bundle_of_le_good le_top hg⟩,he,hc⟩

include p in
theorem step [NoetherianSpace X] (h : Enough z (d+1)) (e : n ∣ l)
    (hl : 0 < l) (hh : ∀ V W : X.Opens, Below V W (l+1))
    (hP : ∀ B : Batch z d (l+1), B.Patches e) : Enough z d := by
  intro T ht
  obtain ⟨B,hB⟩ := Batch.choose h (l+1) T ht
  obtain ⟨C,hC,hc⟩ := B.improve e p hl (hh _ _) (hP B)
  exact ⟨C,hC,hB.trans hc⟩

end Batch

theorem bundle_of_patches {k : Type} [Field k] [Infinite k] [IrreducibleSpace X]
    (p : X ⟶ space k) [Smooth p] (hp : ProjectiveOver p)
    (z : Representative X n) (hn : 0 < n)
    (hP : ∀ {d l : ℕ} (e : n ∣ l) (B : Batch z d (l+1)), B.Patches e) :
    HasBundle z ⊤ := by
  haveI := hp.proper _
  haveI : IsNoetherian X := (AlgebraicGeometry.isNoetherian_iff _).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian p,QuasiCompact.compactSpace_of_compactSpace p⟩
  obtain ⟨b,hb⟩ := height_bound p
  let l := n*(b+1)
  have he : n ∣ l := dvd_mul_right _ _
  have hl : 0 < l := Nat.mul_pos hn (by omega)
  have hle : b ≤ l+1 := by
    have := Nat.le_mul_of_pos_left (b+1) hn
    dsimp [l]
    omega
  have go (d : ℕ) (h : Enough z d) : HasBundle z ⊤ := by
    induction d with
    | zero => exact h.bundle
    | succ d ih =>
      exact ih (Batch.step p h he hl (fun V W => (hb V W).mono hle) (hP he))
  exact go b (enough_start p hp z hn hb)

end Twist

end
end ConjectureE.Gabber
