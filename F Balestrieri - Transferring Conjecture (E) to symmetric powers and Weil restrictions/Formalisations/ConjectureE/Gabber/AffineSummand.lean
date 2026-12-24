import ConjectureE.Gabber.TensorSections
import ConjectureE.Gabber.SingularLocusInduction

/-! # Local construction of an individual summand on an affine chart -/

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
variable {k : Type} [Field k] (p : X ⟶ space k) [LocallyOfFiniteType p]

abbrev source (i : Fin (l+1)) := (B.F i).copies (B.rank^l)

theorem coherent_source (i : Fin (l+1)) : (B.source i).Coherent :=
  (B.coherent i).copies _

theorem bundle_source (i : Fin (l+1)) :
    ((B.source i).restrict (le_top : B.U i ≤ ⊤)).Bundle (B.rank^l * B.rank) :=
  (B.bundle i).copies _

theorem coherent_target : (B.target e).Coherent := by
  intro a
  exact Twisted.tensorAll_coherent B.F B.coherent a

def other (i : Fin (l+1)) : X.Opens :=
  ⟨⋂ j : {j // i ≠ j}, (B.U j : Set X),isOpen_iInter_of_finite fun j => (B.U j).isOpen⟩

theorem mem_other {t : X} {i : Fin (l+1)} :
    t ∈ B.other i ↔ ∀ j, i ≠ j → t ∈ B.U j := by
  change t ∈ (⋂ j : {j // i ≠ j}, (B.U j : Set X)) ↔ _
  rw [Set.mem_iInter,Subtype.forall]
  rfl

include p in
theorem affine_map (i : Fin (l+1)) (hw : IsAffineOpen W) {T : Set X} (ht : T.Finite)
    (htw : T ⊆ W) (h : ∀ j, i ≠ j → T ⊆ B.U j) :
    ∃ (L : X.Opens) (f : ((B.source i).restrict (le_top : W ≤ ⊤)).Hom
      ((B.target e).restrict le_top)), T ⊆ L ∧ L ≤ W ∧ L ≤ B.other i ∧
        ∀ a : Point z W, a.P.Inside L → Function.Bijective (f.app a) := by
  let U := Window.ofAffine hw
  haveI : IsNoetherianRing U.R := U.P.noetherian p
  let V := W ⊓ B.other i
  have hv : T ⊆ V := fun t hx => ⟨htw hx,B.mem_other.mpr fun j hj => h j hj hx⟩
  obtain ⟨K,hK,⟨g⟩,hb⟩ := Twisted.except_factor B.F B.coherent i
  have hk : (K.restrict (le_top : V ≤ ⊤)).Bundle (B.rank^l) := by
    refine hb _ _ fun j hj => ?_
    have hj' : V ≤ B.U j := fun t hx => B.mem_other.mp hx.2 _ hj
    exact (B.bundle j).restrict hj'
  let u := (g.trans ((Twisted.tensorAll B.F).weightIso e)).restrict (le_top : W ≤ ⊤)
  obtain ⟨L,f,hL,hl,hf⟩ := Twisted.local_map
    (F := (B.F i).restrict le_top) (K := K.restrict le_top)
    (H := (B.target e).restrict le_top) U u (hK.restrict le_top) (inf_le_left : V ≤ W)
      hk e ht hv
  exact ⟨L,f,hL,hl.trans inf_le_left,hl.trans inf_le_right,hf⟩

end Batch

end Twist

end
end ConjectureE.Gabber
