import ConjectureE.Gabber.CoherentTwists
import ConjectureE.Gabber.LatticeConditions

/-! # Coherent extension using finitely many affine lattices -/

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

namespace Lattice
variable {F : Twisted z W r} {ι : Type} [Finite ι] {U : ι → X.Opens}
    (L : ∀ i, Lattice F (U i)) (D : PullOpen W) (E : ∀ i, PullOpen (U i))

def conditions := Twisted.toProduct (fun i => (L i).obstruction D (E i))
  (fun i => (L i).test D (E i))

abbrev extension := (conditions L D E).kernel

theorem agrees : Nonempty (((extension L D E).restrict (le_top : W ≤ ⊤)).Iso F) := by
  obtain ⟨e⟩ := (conditions L D E).kernel_iso (le_top : W ≤ ⊤) (by
    intro a x
    exact funext fun i => (L i).test_on_open D (E i) _ a.inside x)
  exact ⟨e.trans (D.compare F ⊤ le_top).symm⟩

omit [Infinite k] in
include p in
theorem coherent (hU : ∀ t : X, ∃ i, t ∈ U i) : (extension L D E).Coherent := by
  apply Twisted.coherent_of_local
  intro t _
  obtain ⟨i,hi⟩ := hU t
  refine ⟨U i,hi,fun a ha => ?_⟩
  apply (L i).finite_inside p D (E i) a ha ((conditions L D E).ι.app a) Subtype.val_injective
  intro x
  exact congrFun (LinearMap.mem_ker.mp x.property) i

end Lattice

end Twist

end
end ConjectureE.Gabber
