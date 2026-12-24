import ConjectureE.GeometricCohomology.DeRham.Compare

/-! # Boundaries and shifted maps over continuous maps -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
namespace Local

variable {X Y Z : TopCat.{0}} {x y : X}

variable {A C : Term X} {B D : Term Y} {f : Y ⟶ X}
variable {P : Resolution X} {Q : Resolution Y} {n m : ℕ}

theorem At.sub {u v w t : A} (h : At x u v) (g : At x w t) : At x (u-w) (v-t) := by
  rw [At,sub_sub_sub_comm]
  exact (A.van x).sub_mem h g

namespace Resolution

theorem Boundary.congr {u v : P.term n} (h : P.Boundary n u) (he : ∀ x, At x u v) :
    P.Boundary n v := by
  cases n with
  | zero => exact fun x => (he x).symm.zero (h x)
  | succ n =>
    obtain ⟨w,hw⟩ := h
    exact ⟨w,fun x => (he x).symm.trans (hw x)⟩

theorem boundary_local {u : P.term n} (h : Zero u) : P.Boundary n u := by
  cases n with
  | zero => exact h
  | succ n =>
    exact ⟨0,fun x => by rw [map_zero,sub_zero]; exact h x⟩

end Resolution

end Local
end DeRham

end
end ConjectureE.GeometricCohomology
