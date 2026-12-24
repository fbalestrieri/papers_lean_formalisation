import Mathlib.GroupTheory.Perm.Sign

/-! # Lifting transpositions in central extensions of symmetric groups -/

namespace ConjectureE.BrauerGeometry.Trace

open Equiv
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 520000
set_option maxRecDepth 3500

variable {ι H : Type} [Fintype ι] [DecidableEq ι] [Group H]

omit [Fintype ι] in
theorem send_pair {x y i j : ι} (h : x ≠ y) (e : i ≠ j) :
    ∃ p : Perm ι, p x = i ∧ p y = j := by
  refine ⟨swap (swap x i y) j * swap x i,?_,?_⟩
  · rw [Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne _ e]
    simpa only [swap_apply_left] using (swap x i).injective.ne h
  · rw [Perm.mul_apply,swap_apply_left]

omit [Fintype ι] in
theorem perm_swap (p : Perm ι) (x y : ι) :
    p * swap x y * p⁻¹ = swap (p x) (p y) := by
  ext i
  obtain ⟨i,rfl⟩ := p.surjective i
  rw [Perm.mul_apply, show p⁻¹ (p i) = i from p.symm_apply_apply _, Perm.mul_apply]
  by_cases hi : i = x
  · rw [hi,swap_apply_left,swap_apply_left]
  by_cases hj : i = y
  · rw [hj,swap_apply_right,swap_apply_right]
  rw [swap_apply_of_ne_of_ne hi hj,swap_apply_of_ne_of_ne (p.injective.ne hi)
    (p.injective.ne hj)]

/-- A lift of the involution x↔y centralizes every lift over the pointwise
stabilizer once it commutes with the kernel and lifts of disjoint swaps. -/
theorem stabilizer_commute {π : H →* Perm ι} (hp : Function.Surjective π)
    {x y : ι} {t : H} (hk : ∀ g, π g = 1 → Commute g t)
    (hd : ∀ g i j, i ≠ x → i ≠ y → j ≠ x → j ≠ y → i ≠ j →
      π g = swap i j → Commute g t)
    (g : H) (hx : π g x = x) (hy : π g y = y) : Commute g t := by
  suffices ∀ s : Finset ι, ∀ b : H, π b x = x → π b y = y →
      (∀ i ∉ s, π b i = i) → Commute b t by
    exact this Finset.univ g hx hy (fun i hi => (hi (Finset.mem_univ _)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro b _ _ h
    exact hk b (Perm.ext fun i => h i (Finset.notMem_empty _))
  | @insert i s hi ih =>
    intro b hbx hby h
    by_cases hbi : π b i = i
    · apply ih b hbx hby
      intro j hj
      by_cases e : j = i
      · rwa [e]
      exact h j (by simp [e,hj])
    have ix : i ≠ x := fun e => hbi (by rw [e,hbx])
    have iy : i ≠ y := fun e => hbi (by rw [e,hby])
    have jx : π b i ≠ x := by simpa only [hbx] using (π b).injective.ne ix
    have jy : π b i ≠ y := by simpa only [hby] using (π b).injective.ne iy
    obtain ⟨c,hc⟩ := hp (swap (π b i) i)
    have hct := hd c _ _ jx jy ix iy hbi hc
    have hcb : Commute (c * b) t := by
      apply ih
      · rw [map_mul,hc,Perm.mul_apply,hbx,swap_apply_of_ne_of_ne jx.symm ix.symm]
      · rw [map_mul,hc,Perm.mul_apply,hby,swap_apply_of_ne_of_ne jy.symm iy.symm]
      intro j hj
      rw [map_mul,hc,Perm.mul_apply]
      by_cases e : j = i
      · rw [e,swap_apply_left]
      have he := h j (by simp [e,hj])
      have hf : j ≠ π b i := by simpa only [he] using (π b).injective.ne e
      rw [he,swap_apply_of_ne_of_ne hf e]
    simpa using hct.inv_left.mul_left hcb

end
end ConjectureE.BrauerGeometry.Trace
