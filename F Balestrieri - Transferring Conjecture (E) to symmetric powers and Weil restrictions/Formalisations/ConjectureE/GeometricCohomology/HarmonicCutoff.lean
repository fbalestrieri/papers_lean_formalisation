import ConjectureE.GeometricCohomology.HarmonicLimits

/-! # Local square convergence and compact cutoffs -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Jet.Smoothing

open MeasureTheory Topology Filter Metric Set
open scoped ContDiff Convolution Topology Pointwise
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ι : Type} {l : Filter ι}
    {u : ι → E → F} {f g : E → F} {w : E → ℝ} {K U : Set E}

namespace Regularity

def LocalSmooth (U : Set E) (u : ι → E → F) : Prop :=
  ∀ i z, z ∈ U → ContDiffAt ℝ ∞ (u i) z

def LocalSmall (μ : Measure E) (l : Filter ι) (U : Set E) (u : ι → E → F) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ U →
    Tendsto (fun i => ∫ z in K, ‖u i z‖ ^ 2 ∂μ) l (𝓝 0)

def LocalSquare (μ : Measure E) (l : Filter ι) (U : Set E) (u : ι → E → F) : Prop :=
  LocalSmall μ (l.curry l) U (fun p => u p.1 - u p.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem LocalSmooth.test (hu : LocalSmooth U u) (hw : Test w) (hs : tsupport w ⊆ U)
    (i : ι) : Test (w • u i) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hw.compact.smul_right⟩
  intro z
  by_cases hz : z ∈ U
  · exact hw.smooth.contDiffAt.smul (hu i z hz)
  apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show z ∉ tsupport w from fun h => hz (hs h))]
    with x hx
  change w x • u i x = 0
  rw [hx,Pi.zero_apply,zero_smul]

omit [FiniteDimensional ℝ E] in
theorem LocalSmall.cut (h : LocalSmall μ l U u) (hu : LocalSmooth U u)
    (hw : Test w) (hs : tsupport w ⊆ U) :
    Tendsto (fun i => square μ (w • u i)) l (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hw.bound
  have K := hw.compact.isCompact
  have ht := (h _ K hs).const_mul (C^2)
  rw [mul_zero] at ht
  refine squeeze_zero (fun i => square_nonneg _ _) (fun i => ?_) ht
  have hc : ContinuousOn (fun x => ‖u i x‖ ^ 2) (tsupport w) :=
    fun x hx => ((hu i x (hs hx)).continuousAt.norm.pow 2).continuousWithinAt
  have he : square μ (w • u i) = ∫ z in tsupport w, ‖(w • u i) z‖ ^ 2 ∂μ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have hz : w x = 0 := not_not.mp fun h' => hx (subset_tsupport _ h')
    simp [hz]
  rw [he,← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((hc.integrableOn_compact K).const_mul _)
  filter_upwards with z
  change ‖w z • u i z‖ ^ 2 ≤ _
  rw [norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2) (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem LocalSquare.cut (h : LocalSquare μ l U u) (hu : LocalSmooth U u)
    (hw : Test w) (hs : tsupport w ⊆ U) :
    CauchySquare μ l (fun i => w • u i) := by
  have hd : LocalSmooth U (fun p : ι × ι => u p.1 - u p.2) :=
    fun p z hz => (hu p.1 z hz).sub (hu p.2 z hz)
  have he := LocalSmall.cut h hd hw hs
  intro ε hε
  have hh := he.eventually (gt_mem_nhds hε)
  rw [eventually_curry_iff] at hh
  exact hh.mono fun i hi => hi.mono fun j hj => by
    change square μ (w • (u i - u j)) < ε at hj
    rwa [smul_sub] at hj

end Regularity
end Jet.Smoothing

end
end ConjectureE.GeometricCohomology
