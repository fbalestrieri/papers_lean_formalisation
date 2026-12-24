import ConjectureE.GeometricCohomology.Jets.Minimum

/-! # Uniform quadratic estimates on compact sets -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

namespace Smoothing

open MeasureTheory Topology Filter Metric Set
open scoped ContDiff Convolution Topology
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

variable [FiniteDimensional ℝ F] {K : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] in
theorem compact_positive (hc : IsCompact K) (Q : E → F → ℝ)
    (ht : ContinuousOn (fun p : E × F => Q p.1 p.2) (K ×ˢ univ))
    (h : ∀ z ∈ K, ∀ v, v ≠ 0 → 0 < Q z v)
    (he : ∀ z ∈ K, ∀ (v : F) (t : ℝ), Q z (t • v) = t^2 * Q z v) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K, ∀ v, ‖v‖^2 ≤ B * Q z v := by
  let T := K ×ˢ sphere (0 : F) 1
  have hc' : IsCompact T := hc.prod (isCompact_sphere _ _)
  have ht' : ContinuousOn (fun p : E × F => Q p.1 p.2) T :=
    ht.mono (prod_mono Subset.rfl (subset_univ _))
  have hp (p : E × F) (hz : p ∈ T) : 0 < Q p.1 p.2 := by
    refine h _ hz.1 _ (fun h => ?_)
    have hv := hz.2
    rw [h] at hv
    simp at hv
  obtain ⟨B,hB⟩ := hc'.exists_bound_of_continuousOn
    (ht'.inv₀ (fun p hz => (hp p hz).ne'))
  refine ⟨max B 1,lt_max_of_lt_right one_pos,fun z hz v => ?_⟩
  by_cases hv : v = 0
  · have hh := he z hz v 0
    simp only [zero_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at hh
    simp [hv,hh]
  let w := ‖v‖⁻¹ • v
  have hw : (z,w) ∈ T := by
    refine ⟨hz,?_⟩
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv
  have hh : 1 ≤ max B 1 * Q z w :=
    (inv_le_iff_one_le_mul₀ (hp (z,w) hw)).mp
      ((le_abs_self _).trans ((hB (z,w) hw).trans (le_max_left _ _)))
  have he' := he z hz w ‖v‖
  rw [show ‖v‖ • w = v from smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v] at he'
  rw [he',mul_left_comm]
  exact le_mul_of_one_le_right (sq_nonneg _) hh

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
