import ConjectureE.BrauerGeometry.TraceWords

/-! # Splitting a central extension by lifted transpositions -/

namespace ConjectureE.BrauerGeometry.Trace

open Equiv
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 520000
set_option maxRecDepth 3500

variable {ι H : Type} [Fintype ι] [DecidableEq ι] [Group H]

namespace Swaps

variable {π : H →* Perm ι} (D : Swaps π) {s : Finset ι} {g h : H}

omit [Fintype ι] in
theorem join (v : D.Word s g) (w : D.Word s h) : D.Word s (g * h) := by
  induction v with
  | one => rwa [one_mul]
  | step i j hi hj _ ih =>
    rw [mul_assoc]
    exact Word.step _ _ hi hj ih

omit [Fintype ι] in
theorem reverse (w : D.Word s g) : D.Word s g⁻¹ := by
  induction w with
  | one => rw [inv_one]; exact Word.one
  | step i j hi hj _ ih =>
    rw [mul_inv_rev,inv_eq_of_mul_eq_one_right (D.square i j)]
    apply D.join ih
    simpa only [mul_one] using (Word.step i j hi hj (Word.one (D := D)))

omit [Fintype ι] in
theorem unique (v : D.Word s g) (w : D.Word s h) (e : π g = π h) : g = h := by
  exact mul_inv_eq_one.mp (D.trivial_word (D.join v (D.reverse w))
    (by rw [map_mul,map_inv,e,mul_inv_cancel]))

theorem generate (p : Perm ι) : ∃ g, D.Word Finset.univ g ∧ π g = p := by
  induction p using Perm.swap_induction_on with
  | one => exact ⟨1, Word.one, map_one π⟩
  | swap_mul p i j _ ih =>
    obtain ⟨g,w,rfl⟩ := ih
    exact ⟨_,Word.step i j (Finset.mem_univ _) (Finset.mem_univ _) w,
      by rw [map_mul,D.proj]⟩

include D in
theorem splitting : ∃ s : Perm ι →* H, ∀ g, π (s g) = g := by
  choose v hv he using D.generate
  exact ⟨⟨⟨v,D.trivial_word (hv 1) (he 1)⟩,fun g h =>
    D.unique (hv _) (D.join (hv _) (hv _)) (by rw [map_mul,he,he,he])⟩,he⟩

end Swaps

theorem splitting_of_pair {π : H →* Perm ι} (hp : Function.Surjective π)
    {x y : ι} {t : H} (hxy : x ≠ y) (ht : π t = swap x y) (hs : t * t = 1)
    (hk : ∀ g, π g = 1 → Commute g t)
    (hd : ∀ g i j, i ≠ x → i ≠ y → j ≠ x → j ≠ y → i ≠ j →
      π g = swap i j → Commute g t) :
    ∃ s : Perm ι →* H, ∀ g, π (s g) = g := by
  obtain ⟨D⟩ := swaps_of_stabilizer hp hxy ht hs (stabilizer_commute hp hk hd)
  exact D.splitting

end
end ConjectureE.BrauerGeometry.Trace
