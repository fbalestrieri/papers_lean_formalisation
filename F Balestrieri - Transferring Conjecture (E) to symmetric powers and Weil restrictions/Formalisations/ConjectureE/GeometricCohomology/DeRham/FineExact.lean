import ConjectureE.GeometricCohomology.DeRham.Shift

/-! # Global exactness of fine resolutions -/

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

variable {A B C : Term X}

namespace Exact

variable (C : Exact X)

theorem exact_global (n : ℕ) (u : C.term (n+1)) (h : Zero (C.d (n+1) u)) :
    ∃ v, ∀ x : X, At x u (C.d n v) := by
  induction n generalizing C with
  | zero =>
    choose v hv using fun x => C.lift 0 x u (h x)
    have he : Zero (C.quot.d 0 v) := by
      intro x
      exact ⟨u,Eventually.of_forall fun y => (hv y).symm⟩
    obtain ⟨w,hw⟩ := (C.fine 0).unite v fun x => C.quot.initial x v (he x)
    exact ⟨w,fun x => (hv x).trans ((C.pres 0).at_eq (hw x))⟩
  | succ n ih =>
    choose v hv using fun x => C.lift (n+1) x u (h x)
    have he : Zero (C.quot.d (n+1) v) := by
      intro x
      exact ⟨u,Eventually.of_forall fun y => (hv y).symm⟩
    obtain ⟨w,hw⟩ := ih C.quot v he
    let a : X → C.term n := w
    obtain ⟨t,ht⟩ := (C.fine (n+1)).unite (fun x => v x - C.d n (a x)) hw
    refine ⟨t,fun x => (hv x).trans (At.trans ?_ ((C.pres (n+1)).at_eq (ht x)))⟩
    rw [At,map_sub,sub_sub_cancel]
    exact C.sq n _ x

end Exact
end Local
end DeRham

end
end ConjectureE.GeometricCohomology
