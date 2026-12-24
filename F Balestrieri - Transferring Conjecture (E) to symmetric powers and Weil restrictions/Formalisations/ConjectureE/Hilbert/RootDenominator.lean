import ConjectureE.Hilbert.RationalBranch
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # Denominators of roots in reciprocal specializations -/

open Polynomial Filter Topology
namespace ConjectureE.Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {α : Type} {l : Filter α} {N : α → ℕ} {d : ℕ}

theorem clear_root {f : ℚ[X]} (hm : f.Monic) {r : ℚ} (hr : eval r f = 0)
    (a : ℤ) (h : ∀ i, (a : ℚ) * f.coeff i ∈ Set.range ((↑) : ℤ → ℚ)) :
    (a : ℚ) * r ∈ Set.range ((↑) : ℤ → ℚ) := by
  have H : f.scaleRoots (a : ℚ) ∈ lifts (algebraMap ℤ ℚ) := by
    refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i f.natDegree with hi|hi|hi
    · obtain ⟨z,hz⟩ := h i
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show f.natDegree - i ≠ 0 by omega)
      refine ⟨z * a ^ n,?_⟩
      change ((↑(z * a ^ n) : ℚ)) = _
      rw [Int.cast_mul,Int.cast_pow,hz,hn,pow_succ]
      ring
    · rw [hi,hm.coeff_natDegree,tsub_self,pow_zero,one_mul]
      exact ⟨1,map_one _⟩
    · rw [coeff_eq_zero_of_natDegree_lt hi,zero_mul]
      exact ⟨0,map_zero _⟩
  obtain ⟨q,hq,_,mq⟩ := lifts_and_natDegree_eq_and_monic H ((monic_scaleRoots_iff _).mpr hm)
  refine IsIntegrallyClosed.algebraMap_eq_of_integral (R := ℤ) (K := ℚ) ⟨q,mq,?_⟩
  rw [← eval_map,hq,scaleRoots_eval_mul,hr,mul_zero]

theorem CommonDenominator.simultaneous {I : Type} (S : Finset I) (x : I → α → ℝ)
    (h : ∀ i ∈ S, CommonDenominator l (x i)) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ᶠ n in l, ∀ i ∈ S, (D : ℝ) * x i n ∈ Set.range ((↑) : ℤ → ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨D,n,H⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨E,m,H'⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨D*E,mul_ne_zero n m,?_⟩
    filter_upwards [H,H'] with a ha ha'
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · obtain ⟨z,hz⟩ := ha
      refine ⟨E*z,?_⟩
      rw [Int.cast_mul,hz,Int.cast_mul]
      ring
    · obtain ⟨z,hz⟩ := ha' i hi
      refine ⟨D*z,?_⟩
      rw [Int.cast_mul,hz,Int.cast_mul,mul_assoc]

theorem eval_denominator (p : ℚ[X]) :
    CommonDenominator l (fun a => (↑(eval (N a : ℚ) p) : ℝ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add,Rat.cast_add]
    exact hp.add hq
  | monomial n r =>
    simp only [eval_monomial,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
    exact (CommonDenominator.rational r).mul
      (.integer (Eventually.of_forall fun a => ⟨↑(N a) ^ n,by simp⟩))

theorem reciprocal_denominator (hN : Tendsto N l atTop) {p : ℚ[X]} (h : p.natDegree ≤ d) :
    CommonDenominator l (fun a => (N a : ℝ)^d * (↑(eval (N a : ℚ)⁻¹ p) : ℝ)) := by
  apply (eval_denominator (reflect d p)).congr
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with a ha
  rw [reflection p h (by positivity : (N a : ℚ) ≠ 0),Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]

/-- The clearing integer depends only on the family. The power of
the denominator of the parameter can be fixed from the degrees. -/
theorem root_denominator {F : ℚ[X][X]} (hm : F.Monic)
    (hd : ∀ i, (F.coeff i).natDegree ≤ d) (hN : Tendsto N l atTop)
    {r : α → ℚ} (hr : ∀ᶠ a in l, eval (r a) (fibre F (N a : ℚ)⁻¹) = 0) :
    CommonDenominator l (fun a => (N a : ℝ)^d * (r a : ℝ)) := by
  let x (i : ℕ) (a : α) := (N a : ℝ)^d * (↑(eval (N a : ℚ)⁻¹ (F.coeff i)) : ℝ)
  obtain ⟨D,n,H⟩ := CommonDenominator.simultaneous (l := l) F.support x
    (fun i _ => reciprocal_denominator hN (hd i))
  refine ⟨D,n,?_⟩
  filter_upwards [H,hr] with a ha h
  have hc : ∀ i, (↑(D * (N a : ℤ)^d) : ℚ) * (fibre F (N a : ℚ)⁻¹).coeff i ∈
      Set.range ((↑) : ℤ → ℚ) := by
    intro i
    rw [fibre,coeff_map]
    by_cases hi : i ∈ F.support
    · obtain ⟨z,hz⟩ := ha i hi
      refine ⟨z,Rat.cast_injective (α := ℝ) ?_⟩
      simp only [Rat.cast_intCast,Rat.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
        hz,x,mul_assoc,Rat.cast_pow,Rat.cast_natCast]
      rfl
    · rw [notMem_support_iff.mp hi,_root_.map_zero,mul_zero]
      exact ⟨0,Int.cast_zero⟩
  obtain ⟨z,hz⟩ := clear_root (hm.map _) h _ hc
  refine ⟨z,?_⟩
  simpa only [Rat.cast_intCast,Rat.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    mul_assoc,Rat.cast_pow,Rat.cast_natCast] using congrArg (Rat.cast : ℚ → ℝ) hz

end
end ConjectureE.Hilbert
