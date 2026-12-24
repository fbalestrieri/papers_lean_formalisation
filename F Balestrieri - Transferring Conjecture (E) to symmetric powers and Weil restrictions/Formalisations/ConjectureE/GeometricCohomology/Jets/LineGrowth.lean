import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Lagrange

/-! # Entire functions with polynomial growth on the complex line -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter Polynomial
namespace Analytification.Connected

variable {m n d r : ℕ}

def Growth {E : Type} [NormedAddCommGroup E] (d : ℕ) (f : E → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M * max 1 ‖z‖ ^ d

theorem dslope_growth {f : ℂ → ℂ} (h : Differentiable ℂ f) (hg : Growth (d+1) f) :
    Growth d (dslope f 0) := by
  obtain ⟨M,hM,hf⟩ := hg
  have hd : Differentiable ℂ (dslope f 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (Filter.univ_mem)).mpr
      h.differentiableOn)
  obtain ⟨R,hR⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  refine ⟨max R (M + ‖f 0‖),le_max_of_le_right (by positivity),fun z => ?_⟩
  rcases le_or_gt ‖z‖ 1 with hz|hz
  · rw [max_eq_left hz,one_pow,mul_one]
    exact (hR z (by simpa using hz)).trans (le_max_left ..)
  have hz' : 0 < ‖z‖ := by linarith
  rw [max_eq_right hz.le,dslope_of_ne _ (norm_pos_iff.mp hz'),slope_def_field,
    sub_zero,norm_div,div_le_iff₀ hz',mul_assoc,← pow_succ]
  refine (norm_sub_le ..).trans ?_
  have h₁ := hf z
  rw [max_eq_right hz.le] at h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  rw [add_mul]
  exact add_le_add h₁ (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz.le))

theorem line_polynomial {f : ℂ → ℂ} (h : Differentiable ℂ f) (hg : Growth d f) :
    ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ z, eval z p = f z := by
  induction d generalizing f with
  | zero =>
    obtain ⟨M,_,hf⟩ := hg
    simp only [pow_zero,mul_one] at hf
    obtain ⟨c,hc⟩ := h.exists_const_forall_eq_of_bounded
      (Metric.isBounded_range_iff.mpr ⟨M+M,fun x y => by
        rw [dist_eq_norm]
        exact (norm_sub_le ..).trans (add_le_add (hf x) (hf y))⟩)
    exact ⟨C c,by simp,fun z => by rw [eval_C,hc]⟩
  | succ d ih =>
    have hd : Differentiable ℂ (dslope f 0) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope (Filter.univ_mem)).mpr
        h.differentiableOn)
    obtain ⟨p,hp,he⟩ := ih hd (dslope_growth h hg)
    refine ⟨p * X + C (f 0),(natDegree_add_le _ _).trans (max_le ?_ (by simp)),fun z => ?_⟩
    · exact (natDegree_mul_le).trans (by rw [natDegree_X];omega)
    · rw [eval_add,eval_mul,eval_X,eval_C,he]
      by_cases hz : z = 0
      · simp [hz]
      rw [dslope_of_ne _ hz,slope_def_field,sub_zero,div_mul_cancel₀ _ hz,sub_add_cancel]

abbrev node (i : ℕ) : ℂ := i
abbrev weight (d : ℕ) (i : ℕ) := Lagrange.basis (Finset.range (d+1)) node i

theorem line_interpolation {f : ℂ → ℂ} (h : Differentiable ℂ f) (hg : Growth d f) (z : ℂ) :
    (∑ i ∈ Finset.range (d+1), f (node i) * eval z (weight d i)) = f z := by
  obtain ⟨p,hp,he⟩ := line_polynomial h hg
  have H := Lagrange.eq_interpolate_of_eval_eq (s := Finset.range (d+1))
    (v := node) (f := p) (f ∘ node)
    ((Nat.cast_injective (R := ℂ)).injOn) (by
      apply lt_of_le_of_lt degree_le_natDegree
      rw [Finset.card_range]
      exact_mod_cast Nat.lt_succ_of_le hp) (fun _ _ => he _)
  rw [← he z,H,Lagrange.interpolate_apply,eval_finsetSum]
  simp only [Function.comp_apply,eval_mul,eval_C,weight]

theorem Growth.comp {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {f : E → ℂ}
    (h : Growth d f) (g : F → E) {C : ℝ} (hc : 1 ≤ C)
    (hg : ∀ z, ‖g z‖ ≤ C * max 1 ‖z‖) : Growth d (f ∘ g) := by
  obtain ⟨M,hM,hf⟩ := h
  have hC : 0 ≤ C := by linarith
  refine ⟨M * C ^ d,by positivity,fun z => ?_⟩
  rw [mul_assoc,← mul_pow]
  exact (hf _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (max_le (one_le_mul_of_one_le_of_one_le hc (le_max_left ..)) (hg z)) d) hM)

theorem Growth.line {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ}
    (h : Growth d f) (x v : E) : Growth d (fun z : ℂ => f (x + z • v)) := by
  apply h.comp (fun z : ℂ => x + z • v) (C := 1 + ‖x‖ + ‖v‖) (by linarith [norm_nonneg x,norm_nonneg v])
  intro z
  rw [add_mul,add_mul,mul_comm ‖v‖]
  apply (norm_add_le ..).trans
  rw [norm_smul]
  exact add_le_add (le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_right (by positivity) (le_max_left ..)))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

end Analytification.Connected

end
end ConjectureE.GeometricCohomology.Jet
