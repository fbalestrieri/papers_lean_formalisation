import Mathlib.RingTheory.Unramified.Finite
import ConjectureE.GeometricCohomology.Restriction.Projected

/-! # Projection factors uniformly over the whole fibre -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Algebra
variable {A R P : Type} [CommRing A] [CommRing R] [CommRing P] [Algebra P A]

def splittingIdeal (P A : Type) [CommRing P] [CommRing A] [Algebra P A] : Ideal A where
  carrier := {g | FactorsFree P A g}
  zero_mem' := ⟨0,fun _ => 0,fun _ => 0,fun _ => by simp⟩
  add_mem' := by
    rintro a b ⟨s,v,w,h⟩ ⟨t,v',w',h'⟩
    refine ⟨s+t,Fin.append v v',Fin.append w w',fun x => ?_⟩
    rw [add_smul,h,h',Fin.sum_univ_add]
    simp
  smul_mem' := by
    rintro a b ⟨s,v,w,h⟩
    refine ⟨s,v,fun i => a • w i,fun x => ?_⟩
    rw [smul_assoc,h,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end
end ConjectureE.GeometricCohomology.Lefschetz
