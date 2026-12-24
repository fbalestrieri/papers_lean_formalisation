import ConjectureE.Gabber.CoherentExtension
import ConjectureE.Gabber.SimultaneousLattices

/-! # Global coherent twisted modules locally free on a prescribed affine open -/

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

theorem affine_cover [CompactSpace X] :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → X.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ ∀ t : X, ∃ i, t ∈ U i := by
  let C := X.affineCover.finiteSubcover
  refine ⟨C.I₀,inferInstance,fun i => (C.f i).opensRange,fun i => isAffineOpen_opensRange _,
    fun t => ?_⟩
  obtain ⟨i,x,hx⟩ := C.exists_eq t
  exact ⟨i,x,hx⟩

include p in
theorem coherent_on_affine [CompactSpace X] [IsSeparated p]
    (z : Representative X n) (hn : 0 < n) (hW : IsAffineOpen W) :
    ∃ (F : Twisted z ⊤ 1) (m : ℕ), F.Coherent ∧ 0 < m ∧
      (F.restrict (le_top : W ≤ ⊤)).Bundle m := by
  obtain ⟨ι,_,U,hU,hu⟩ := affine_cover (X := X)
  obtain ⟨H,m,hm,hH,hp⟩ := (affine_open_bundle p z hn hW).normalise p hW hn
  obtain ⟨d,hd,⟨L⟩⟩ := Lattice.simultaneous p hW hU hn hm hH hp
  let D := PullOpen.affine p hW
  let E := fun i => PullOpen.affine p (hU i)
  obtain ⟨e⟩ := Lattice.agrees L D E
  exact ⟨Lattice.extension L D E,d*m,Lattice.coherent p L D E hu,
    Nat.mul_pos hd hm,e.symm.bundle (hH.copies d)⟩

end Twist

end
end ConjectureE.Gabber
