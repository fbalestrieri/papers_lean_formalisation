import ConjectureE.BrauerGeometry.TraceSwaps

/-! # Normal form for a word of lifted transpositions -/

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

/-- Words in the lifted transpositions with both endpoints in s. -/
inductive Word (s : Finset ι) : H → Prop
  | one : Word s 1
  | step {g : H} (i j : ι) : i ∈ s → j ∈ s → Word s g → Word s (D.u i j * g)

omit [Fintype ι]

theorem exchange (g : H) (i j : ι) : g * D.u i j = D.u (π g i) (π g j) * g := by
  rw [← D.conj,inv_mul_cancel_right]

theorem left_step {x j k : ι} (hs : x ∉ s) (hj : j ∈ insert x s) (hk : k ∈ insert x s)
    (w : D.Word s h) :
    ∃ b ∈ insert x s, ∃ t, D.Word s t ∧ D.u x j * (D.u x k * h) = D.u x b * t := by
  rcases Finset.mem_insert.mp hk with ek | hk'
  · exact ⟨j,hj,h,w,by rw [ek,D.diag,one_mul]⟩
  rcases Finset.mem_insert.mp hj with ej | hj'
  · exact ⟨k,hk,h,w,by rw [ej,D.diag,one_mul]⟩
  by_cases e : k = j
  · exact ⟨x,Finset.mem_insert_self _ _,h,w,by rw [e,← mul_assoc,D.square,D.diag]⟩
  by_cases hx : k = x
  · exact ⟨j,hj,h,w,by rw [hx,D.diag,one_mul]⟩
  refine ⟨k,hk,_,Word.step k j hk' hj' w,?_⟩
  have hjx : j ≠ x := fun h => hs (h ▸ hj')
  rw [← mul_assoc,← mul_assoc,D.exchange (D.u x k),D.proj,swap_apply_right,
    swap_apply_of_ne_of_ne hjx (Ne.symm e)]

theorem normal_form {x : ι} (hs : x ∉ s) (w : D.Word (insert x s) g) :
    ∃ b ∈ insert x s, ∃ t, D.Word s t ∧ g = D.u x b * t := by
  induction w with
  | one => exact ⟨x,Finset.mem_insert_self _ _,1,Word.one,by rw [D.diag,mul_one]⟩
  | @step g i j hi hj _ ih =>
    obtain ⟨k,hk,h,w,rfl⟩ := ih
    rcases Finset.mem_insert.mp hi with ei | hi'
    · rw [ei]
      exact D.left_step hs hj hk w
    rcases Finset.mem_insert.mp hj with ej | hj'
    · rw [ej,D.symm i x]
      exact D.left_step hs hi hk w
    have xi : x ≠ i := fun e => hs (e.symm ▸ hi')
    have xj : x ≠ j := fun e => hs (e.symm ▸ hj')
    have hb : swap i j k ∈ insert x s := by
      by_cases ki : k = i
      · rwa [ki,swap_apply_left]
      by_cases kj : k = j
      · rwa [kj,swap_apply_right]
      rwa [swap_apply_of_ne_of_ne ki kj]
    refine ⟨_,hb,_,Word.step i j hi' hj' w,?_⟩
    rw [← mul_assoc,D.exchange,D.proj,swap_apply_of_ne_of_ne xi xj,mul_assoc]

theorem fixed_outside (w : D.Word s g) {x : ι} (hx : x ∉ s) : π g x = x := by
  induction w with
  | one => rw [map_one];rfl
  | step i j hi hj _ ih =>
    rw [map_mul,D.proj,Perm.mul_apply,ih,swap_apply_of_ne_of_ne]
    · exact fun e => hx (e.symm ▸ hi)
    · exact fun e => hx (e.symm ▸ hj)

theorem trivial_word (w : D.Word s g) (e : π g = 1) : g = 1 := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    cases w with
    | one => rfl
    | step i j hi => exact (Finset.notMem_empty _ hi).elim
  | @insert x s hx ih =>
    obtain ⟨b,_,h,v,rfl⟩ := D.normal_form hx w
    have hb : b = x := by
      have ex := DFunLike.congr_fun e x
      rw [map_mul,D.proj,Perm.mul_apply,D.fixed_outside v hx,swap_apply_left] at ex
      exact ex
    rw [hb,D.diag,one_mul] at e ⊢
    exact ih v e

end Swaps

end
end ConjectureE.BrauerGeometry.Trace
