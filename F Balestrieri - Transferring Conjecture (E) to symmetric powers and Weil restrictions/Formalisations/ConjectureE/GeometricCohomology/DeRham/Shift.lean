import ConjectureE.GeometricCohomology.DeRham.Fine

/-! # Local exactness survives passage to the Godement quotient -/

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

/-- Local exactness means that a closed germ has a primitive germ. -/
structure Exact (X : TopCat.{0}) where
  term : ℕ → Term X
  d : (n : ℕ) → term n →ₗ[ℝ] term (n+1)
  fine : ∀ n, Fine (term n)
  pres : ∀ n, LocalMap (d n)
  sq : ∀ n u, Zero (d (n+1) (d n u))
  initial : ∀ x u, d 0 u ∈ (term 1).van x → u ∈ (term 0).van x
  lift : ∀ n x u, d (n+1) u ∈ (term (n+2)).van x → ∃ v, At x u (d n v)

namespace Exact

variable (C : Exact X)

theorem closed_near (n : ℕ) (u : X → C.term n) (x : X)
    (hu : pointwise (C.d n) u ∈ (C.term (n+1)).quot.van x) :
    ∃ w : C.term n, ∀ᶠ y in 𝓝 x, At y (C.d n (u y)) (C.d n w) := by
  obtain ⟨v,hv⟩ := (van_quot (fun y => C.d n (u y))).mp hu
  have he : C.d (n+1) v ∈ (C.term (n+2)).van x :=
    ((C.pres (n+1)).at_eq hv.self_of_nhds.symm).zero (C.sq n _ x)
  obtain ⟨w,hw⟩ := C.lift n x v he
  exact ⟨w,(hv.and hw.near).mono fun _ h => h.1.trans h.2⟩

theorem lift_quot (n : ℕ) (u : X → C.term (n+1)) (x : X)
    (hu : pointwise (C.d (n+1)) u ∈ (C.term (n+2)).quot.van x) :
    ∃ v, At x (A := (C.term (n+1)).quot) u (pointwise (C.d n) v) := by
  obtain ⟨w,hw⟩ := C.closed_near (n+1) u x hu
  have he (y : X) (h : At y (C.d (n+1) (u y)) (C.d (n+1) w)) :
      ∃ v : C.term n, At y (u y - C.d n v) w := by
    obtain ⟨v,hv⟩ := C.lift n y (u y-w) (by rw [map_sub]; exact h)
    refine ⟨v,?_⟩
    rw [At,sub_right_comm]
    exact hv
  choose! v hv using he
  refine ⟨v,w,?_⟩
  exact hw.mono fun y hy => hv y hy

def quot : Exact X where
  term n := (C.term n).quot
  d n := pointwise (C.d n)
  fine n := (C.fine n).quot
  pres n := (C.pres n).pointwise
  sq n u x := by
    refine ⟨(0 : C.term (n+2)),Eventually.of_forall fun y => ?_⟩
    rw [At,sub_zero]
    exact C.sq n ((show X → C.term n from u) y) y
  initial x u h := by
    obtain ⟨w,hw⟩ := C.closed_near 0 u x h
    refine ⟨w,hw.mono fun y hy => ?_⟩
    exact C.initial y _ (by rw [map_sub]; exact hy)
  lift n x u h := C.lift_quot n u x h

end Exact
end Local
end DeRham

end
end ConjectureE.GeometricCohomology
