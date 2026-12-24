import ConjectureE.ComparisonTheory.CurvePerturb

/-! # Lipschitz interpolation of finitely many moving points -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter Direct
open scoped NNReal

namespace Punctures

variable {T ι : Type} [TopologicalSpace T] [Fintype ι]

theorem radius (c : ι → ℂ) (hc : Function.Injective c) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → r ≤ dist (c i) (c j) := by
  have H : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → r ≤ dist (c i) (c j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => False.elim (h' h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr (hc.ne h)))]
      with r hr using fun _ => le_of_lt hr
  exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and H).exists

def tent (r : ℝ) (c z : ℂ) := max (r - dist z c) 0

theorem tent_le (r : ℝ) (c z w : ℂ) : |tent r c z - tent r c w| ≤ dist z w := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact abs_dist_sub_le z w c

def shift (r : ℝ) (c : ι → ℂ) (v : ι → ℂ) (z : ℂ) := ∑ i, tent r (c i) z • v i

theorem shift_dist (r : ℝ) (c : ι → ℂ) (v : ι → ℂ) (z w : ℂ) :
    dist (shift r c v z) (shift r c v w) ≤ (∑ i, ‖v i‖) * dist z w := by
  rw [dist_eq_norm,shift,shift,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (tent_le _ _ _ _) (norm_nonneg _)

theorem shift_at {r : ℝ} (hr : 0 < r) (c : ι → ℂ)
    (hs : ∀ i j, i ≠ j → r ≤ dist (c i) (c j)) (v : ι → ℂ) (i : ι) :
    shift r c v (c i) = r • v i := by
  classical
  rw [shift,Finset.sum_eq_single i]
  · rw [tent,dist_self,sub_zero,max_eq_left hr.le]
  · intro j _ hj
    rw [tent,max_eq_right (sub_nonpos.mpr (hs i j hj.symm)),zero_smul]
  · simp

end Punctures
end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
