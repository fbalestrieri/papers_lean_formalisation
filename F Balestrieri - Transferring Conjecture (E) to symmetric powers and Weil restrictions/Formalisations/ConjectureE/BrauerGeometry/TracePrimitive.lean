import ConjectureE.BrauerGeometry.TraceFactor
import ConjectureE.BrauerGeometry.TraceSplitting

/-! # Detection of symmetric group two-cocycles by one inertia involution -/

namespace ConjectureE.BrauerGeometry.Trace

open Equiv
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 520000
set_option maxRecDepth 3500

variable {ι H : Type} [Fintype ι] [DecidableEq ι] [Group H]

variable {A : Type} [AddCommGroup A]

/-- A constant two-cocycle on a symmetric group is a coboundary if a single
transposition has an involutive lift and its lift commutes with the lifts
of each disjoint transposition. The cocycle need not be normalized. -/
theorem symmetric_primitive {x y : ι} (hxy : x ≠ y)
    (c : Perm ι → Perm ι → A)
    (cycle : ∀ g h t, c h t + c g (h*t) = c g h + c (g*h) t)
    (square : ∃ a : A, a + a = c (swap x y) (swap x y) + c 1 1)
    (disjoint : ∀ i j, i ≠ x → i ≠ y → j ≠ x → j ≠ y → i ≠ j →
      c (swap i j) (swap x y) = c (swap x y) (swap i j)) :
    ∃ b : Perm ι → A, ∀ g h, b g + b h - b (g*h) = c g h := by
  let f : Factor (Perm ι) A := ⟨c,cycle⟩
  obtain ⟨a,ha⟩ := square
  let t : f.Lift := ⟨swap x y,a⟩
  have ht : f.project t = swap x y := rfl
  have hs : t * t = 1 := by
    refine Factor.Lift.ext (swap_mul_self x y) ?_
    change a + a - c (swap x y) (swap x y) = c 1 1
    rw [ha,add_sub_cancel_left]
  have hd (g : f.Lift) (i j : ι) (hix : i ≠ x) (hiy : i ≠ y)
      (hjx : j ≠ x) (hjy : j ≠ y) (hij : i ≠ j)
      (he : f.project g = swap i j) : Commute g t := by
    apply f.commute
    · rw [he,ht]
      exact (Perm.disjoint_swap_swap (by simp [hix,hiy,hjx,hjy,hij,hxy])).commute
    rw [he,ht]
    exact disjoint i j hix hiy hjx hjy hij
  obtain ⟨s,e⟩ := splitting_of_pair f.project_surjective hxy ht hs
    (fun g h => f.central g t h) hd
  exact f.primitive s e

end
end ConjectureE.BrauerGeometry.Trace
