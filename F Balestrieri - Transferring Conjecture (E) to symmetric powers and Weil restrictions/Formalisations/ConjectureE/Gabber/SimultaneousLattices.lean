import ConjectureE.Gabber.LatticeConditions

/-! # Simultaneous choices of lattices after taking copies -/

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
variable {k : Type} [Field k] [Infinite k] (p : X ⟶ space k) [LocallyOfFiniteType p]
variable {m l : ℕ}

namespace Lattice
variable {F : Twisted z W 1}

def multiply {i d : ℕ} (h : i ∣ d) (L : Lattice (F.copies i) V) :
    Lattice (F.copies d) V := by
  let j := d / i
  have he : i * j = d := Nat.mul_div_cancel' h
  refine ⟨L.H.copies j,j * L.m,L.bundle.copies j,?_⟩
  let e := (L.iso.copies j).trans ((F.copies_copies i j).restrict inf_le_left)
  rw [he] at e
  exact e

variable [IsSeparated p]

include p in
theorem one (hW : IsAffineOpen W) (hV : IsAffineOpen V) (hn : 0 < n)
    (hm : 0 < m) (hF : F.Bundle m) (hp : (F.power n).HasBasis (m^n)) :
    ∃ i : ℕ, 0 < i ∧ Nonempty (Lattice (F.copies i) V) := by
  haveI : IsSeparated (terminal.from X) := by rw [← terminal.comp_from p]; infer_instance
  have h := hW.inf hV
  obtain ⟨H,l,hl,hH,hq⟩ := (affine_open_bundle p z hn hV).normalise p hV hn
  have j : W ⊓ V ≤ W := inf_le_left
  have k : W ⊓ V ≤ V := inf_le_right
  obtain ⟨i,t,hi,_,_,⟨e⟩⟩ := Twisted.match_copies p h hn hm hl (hF.restrict j) (hH.restrict k)
    (F.power_basis_restrict n j hp) (H.power_basis_restrict n k hq)
  exact ⟨i,hi,⟨⟨H.copies t,t*l,hH.copies t,e.symm⟩⟩⟩

include p in
theorem simultaneous {ι : Type} [Fintype ι] {U : ι → X.Opens}
    (hW : IsAffineOpen W) (hU : ∀ i, IsAffineOpen (U i)) (hn : 0 < n)
    (hm : 0 < m) (hF : F.Bundle m) (hp : (F.power n).HasBasis (m^n)) :
    ∃ d : ℕ, 0 < d ∧ Nonempty (∀ i, Lattice (F.copies d) (U i)) := by
  choose t ht hl using fun i => one p hW (hU i) hn hm hF hp
  exact ⟨∏ i, t i,Finset.prod_pos fun i _ => ht i,
    ⟨fun i => (hl i).some.multiply (Finset.dvd_prod_of_mem t (Finset.mem_univ i))⟩⟩

end Lattice

end Twist

end
end ConjectureE.Gabber
