import ConjectureE.GeometricCohomology.RootChart

/-! # Base change of the root chart to a principal open -/

open scoped nonZeroDivisors
namespace ConjectureE.GeometricCohomology.Ramification
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 820000
set_option maxRecDepth 3500

variable {k K F L E M : Type} [Field k] [Field K] [Field F] [Field L] [Field E] [Field M]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

open Polynomial
variable {s : A} {n : ℕ}

/-- Present a map out of an integral root chart by the base map and
the specified root. -/
def fromRoot (f : A →+* B) (x : B) (hx : x^n = f s) : cover s n →+* B :=
  AdjoinRoot.lift f x (by rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero,hx])

theorem fromRoot_comp (f : A →+* B) (x : B) (hx : x^n = f s) :
    (fromRoot f x hx).comp (algebraMap A (cover s n)) = f :=
  AdjoinRoot.lift_comp_of _

end
end ConjectureE.GeometricCohomology.Ramification
