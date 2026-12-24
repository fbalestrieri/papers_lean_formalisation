import ConjectureE.Gabber.TwistedCandidates

/-! # Separating one distinguished factor from a tensor product -/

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

namespace Twisted

def tensorAll : ∀ {l : ℕ}, (Fin l → Twisted z W 1) → Twisted z W l
  | 0, _ => scalars z W
  | l+1, F => (tensorAll (fun i : Fin l => F i.succ)).tensor (F 0)

theorem tensorAll_coherent (F : Fin l → Twisted z W 1) (h : ∀ i, (F i).Coherent) :
    (tensorAll F).Coherent := by
  induction l with
  | zero => exact (scalar_bundle z W).coherent
  | succ l ih => exact (ih (fun i => F i.succ) (fun i => h i.succ)).tensor (h 0)

theorem tensorAll_bundle (F : Fin l → Twisted z W 1) (e : V ≤ W)
    (h : ∀ i, ((F i).restrict e).Bundle m) : ((tensorAll F).restrict e).Bundle (m^l) := by
  induction l with
  | zero => rw [pow_zero]; exact (scalar_bundle z W).restrict e
  | succ l ih =>
    rw [pow_succ]
    exact (ih (fun i => F i.succ) (fun i => h i.succ)).tensor (h 0)

def Except (F : Fin (l+1) → Twisted z W 1) (i : Fin (l+1)) (H : Twisted z W l) :
    Prop :=
  H.Coherent ∧ Nonempty (((F i).tensor H).Iso (tensorAll F)) ∧
    ∀ {V : X.Opens} (e : V ≤ W) (m : ℕ), (∀ j, i ≠ j → ((F j).restrict e).Bundle m) →
      (H.restrict e).Bundle (m^l)

theorem except_first (F : Fin (l+1) → Twisted z W 1) (h : ∀ i, (F i).Coherent) :
    ∃ H, Except F 0 H := by
  let L : Fin l → Twisted z W 1 := fun i => F i.succ
  refine ⟨tensorAll L,tensorAll_coherent L (fun i => h i.succ),
    ⟨(F 0).comm (tensorAll L)⟩,?_⟩
  intro V e m hg
  exact tensorAll_bundle L e (fun i => hg i.succ (Fin.succ_ne_zero i).symm)

theorem except_factor (F : Fin (l+1) → Twisted z W 1) (h : ∀ i, (F i).Coherent)
    (i : Fin (l+1)) : ∃ H, Except F i H := by
  induction l with
  | zero =>
    rw [show i = 0 by omega]
    exact except_first F h
  | succ l ih =>
    cases i using Fin.cases with
    | zero => exact except_first F h
    | succ i =>
      let L : Fin (l+1) → Twisted z W 1 := fun j => F j.succ
      obtain ⟨H,hH,⟨e⟩,hb⟩ := ih L (fun i => h i.succ) i
      refine ⟨H.tensor (F 0),hH.tensor (h 0),
        ⟨((L i).assoc H (F 0)).symm.trans (e.tensor (Iso.refl (F 0)))⟩,?_⟩
      intro U j m hg
      rw [pow_succ]
      exact (hb j m (fun t ht => hg t.succ (fun he => ht (Fin.succ_injective _ he)))).tensor
        (hg 0 (Fin.succ_ne_zero _))

end Twisted

end Twist

end
end ConjectureE.Gabber
