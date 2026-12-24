import ConjectureE.GeometricCohomology.Jets.CompactQuadratic

/-! # Uniform bounds from positivity on the kernel of a constraint -/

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

omit [FiniteDimensional ℝ F] [NormedSpace ℝ F] in
theorem penalty {T : Set F} (hc : IsCompact T) {Q R : F → ℝ}
    (ht : ContinuousOn Q T) (hr : ContinuousOn R T)
    (hn : ∀ z ∈ T, 0 ≤ R z) (hp : ∀ z ∈ T, R z = 0 → 0 < Q z) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ T, 0 < Q z + B * R z := by
  let S := T ∩ Q ⁻¹' Iic 0
  have hs : S ⊆ T := inter_subset_left
  have hk := hc.of_isClosed_subset (ht.preimage_isClosed_of_isClosed hc.isClosed isClosed_Iic) hs
  have h₁ (z) (hz : z ∈ S) : 0 < R z :=
    lt_of_le_of_ne (hn z hz.1) (fun h => (hp z hz.1 h.symm).not_ge hz.2)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    ((continuousOn_const.sub (ht.mono hs)).div (hr.mono hs)
      (fun z hz => (h₁ z hz).ne') (f := fun z => (1:ℝ) - Q z))
  refine ⟨max B 1,lt_max_of_lt_right one_pos,fun z hz => ?_⟩
  by_cases h : Q z ≤ 0
  · have hm : z ∈ S := ⟨hz,h⟩
    have hu := (div_le_iff₀ (h₁ z hm)).mp
      ((le_abs_self _).trans ((hB z hm).trans (le_max_left _ 1)))
    linarith
  exact add_pos_of_pos_of_nonneg (lt_of_not_ge h)
    (mul_nonneg (le_max_of_le_right zero_le_one) (hn _ hz))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] in
theorem kernel_control (hc : IsCompact K) (Q R : E → F → ℝ)
    (ht : ContinuousOn (fun p : E × F => Q p.1 p.2) (K ×ˢ univ))
    (hr : ContinuousOn (fun p : E × F => R p.1 p.2) (K ×ˢ univ))
    (hn : ∀ z ∈ K, ∀ v, 0 ≤ R z v)
    (hp : ∀ z ∈ K, ∀ v, v ≠ 0 → R z v = 0 → 0 < Q z v)
    (hQ : ∀ z ∈ K, ∀ (v : F) (t : ℝ), Q z (t • v) = t^2 * Q z v)
    (hR : ∀ z ∈ K, ∀ (v : F) (t : ℝ), R z (t • v) = t^2 * R z v) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ z ∈ K, ∀ v, ‖v‖^2 ≤ B * (Q z v + C * R z v) := by
  let T := K ×ˢ sphere (0 : F) 1
  have hc' : IsCompact T := hc.prod (isCompact_sphere _ _)
  have he : T ⊆ K ×ˢ (univ : Set F) := prod_mono Subset.rfl (subset_univ _)
  obtain ⟨C,hC,hb⟩ := penalty hc' (ht.mono he) (hr.mono he) (fun z hz => hn _ hz.1 _)
    (fun z hz => hp _ hz.1 _ (by
      intro hh
      have hh' := hz.2
      rw [hh] at hh'
      simp at hh'))
  let P := fun z v => Q z v + C * R z v
  have hh (z) (hz : z ∈ K) (v : F) (t : ℝ) : P z (t • v) = t^2 * P z v := by
    unfold P
    rw [hQ z hz,hR z hz]
    ring
  have hh' (z) (hz : z ∈ K) (v : F) (hv : v ≠ 0) : 0 < P z v := by
    let w := ‖v‖⁻¹ • v
    have hw : (z,w) ∈ T := by
      refine ⟨hz,?_⟩
      rw [mem_sphere,dist_zero_right]
      exact norm_smul_inv_norm (𝕜 := ℝ) hv
    have hu := hh z hz w ‖v‖
    rw [show ‖v‖ • w = v from smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v] at hu
    rw [hu]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) (hb (z,w) hw)
  obtain ⟨B,hB,h⟩ := compact_positive hc P (ht.add (continuousOn_const.mul hr)) hh' hh
  exact ⟨B,C,hB,hC,h⟩

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
