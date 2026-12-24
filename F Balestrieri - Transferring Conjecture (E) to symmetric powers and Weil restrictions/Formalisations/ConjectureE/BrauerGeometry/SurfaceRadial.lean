import ConjectureE.BrauerGeometry.SurfacePure
import ConjectureE.GeometricCohomology.HarmonicEquation
import ConjectureE.GeometricCohomology.DeRham.Primitive
import Mathlib.Analysis.Complex.MeanValue

/-! # Radial mean-value formula on a complex surface -/

namespace ConjectureE.BrauerGeometry.Surface
noncomputable section

open GeometricCohomology GeometricCohomology.Jet.Smoothing GeometricCohomology.DeRham TopologicalSpace Module
open scoped ComplexConjugate ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

local notation "V" => Fin 2 → ℂ
local notation "A" n:arg => Alt (V) n
attribute [local instance] formGroup altGroup altSpace

namespace Limits
open MeasureTheory Topology Filter Metric Set
open scoped ContDiff Convolution Topology Pointwise
open Regularity
variable {ι : Type} {l : Filter ι}
    {μ : Measure (V)} [μ.IsAddHaarMeasure] {U K : Set (V)}

open DeRham.Projective

def radial : (V) → ℝ := (bump ℝ) ∘ len

theorem len_formula (v : V) : len v = ∑ i, ‖v i‖ ^ 2 := by
  simp [len,hermitian,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

theorem radial_support : Function.support radial ⊆ ball 0 1 := by
  intro v hv
  have he : len v ∈ Function.support (bump ℝ) := hv
  rw [ContDiffBump.support_eq,mem_ball,dist_zero_right,Real.norm_eq_abs] at he
  have hl : len v < 1 := (le_abs_self _).trans_lt he
  rw [mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one]
  rw [len_formula] at hl
  intro i
  have hi := (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_lt hl
  nlinarith

theorem radial_test : Test radial := by
  refine ⟨(bump ℝ).contDiff.comp (contDiff_iff_contDiffAt.mpr fun _ => len_smooth _),?_⟩
  exact (isCompact_closedBall (0 : V) 1).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (radial_support.trans ball_subset_closedBall) isClosed_closedBall)

theorem radial_mass (μ : Measure (V)) [μ.IsAddHaarMeasure] :
    0 < ∫ t, radial t ∂μ := by
  refine radial_test.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    radial_test.compact (fun _ => (bump ℝ).nonneg) (x := 0) ?_
  have h : len (0 : V) = 0 := by simp [len_formula]
  rw [radial,Function.comp_apply,h,(bump ℝ).one_of_mem_closedBall
    (mem_closedBall_self (bump ℝ).rIn_pos.le)]
  exact one_ne_zero

def unit (μ : Measure (V)) : (V) → ℝ := (∫ t, radial t ∂μ)⁻¹ • radial

def mollifier (μ : Measure (V)) (r : ℝ) : (V) → ℝ := scale (unit μ) r

theorem mollifier_unit (μ : Measure (V)) [μ.IsAddHaarMeasure] (r : ℝ) (hr : 0 < r) :
    UnitKernel μ r (mollifier μ r) := by
  refine ⟨(test_smul radial_test _).scale hr,?_,?_,?_⟩
  · intro v hv
    have hh : r⁻¹ • v ∈ Function.support radial := by
      intro he
      exact hv (by simp [mollifier,scale,unit,he])
    have hm := radial_support hh
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at hm
    rw [mem_ball,dist_zero_right]
    simpa using (inv_mul_lt_iff₀ hr).mp hm
  · simp only [mollifier,scale_integral hr,unit,Pi.smul_apply,integral_const_mul,smul_eq_mul,inv_mul_cancel₀ (radial_mass μ).ne']
  intro v
  exact mul_nonneg (by positivity)
    (mul_nonneg (inv_nonneg.mpr (radial_mass μ).le) ((bump ℝ).nonneg))

theorem rotate_kernel (μ : Measure (V)) (r : ℝ) (c : ℂ) (hc : ‖c‖ = 1) (v : V) :
    mollifier μ r (c • v) = mollifier μ r v := by
  have h (z : V) : radial (c • z) = radial z := by
    simp [radial,len_formula,hc]
  simp only [mollifier,scale,unit,Pi.smul_apply,smul_comm r⁻¹ c,h]

theorem integral_rotate (μ : Measure (V)) [μ.IsAddHaarMeasure] {c : ℂ} (hc : ‖c‖ = 1)
    (g : (V) → ℂ) : (∫ t, g (c • t) ∂μ) = ∫ t, g t ∂μ := by
  have hn : c ≠ 0 := by intro h;simp [h] at hc
  let L : (V) →ₗ[ℂ] (V) := c • LinearMap.id
  have hd : LinearMap.det (L.restrictScalars ℝ) = 1 := by
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
    change Complex.normSq (LinearMap.det L) = 1
    rw [Complex.normSq_eq_norm_sq]
    simp [L,LinearMap.det_smul,hc]
  calc
    _ = ∫ t, g t ∂(Measure.map (fun v => c • v) μ) :=
      (integral_map_equiv (Homeomorph.smulOfNeZero c hn).toMeasurableEquiv g).symm
    _ = ∫ t, g t ∂μ := by
      change ∫ t, g t ∂(Measure.map (L.restrictScalars ℝ) μ) = _
      rw [μ.map_linearMap_addHaar_eq_smul_addHaar (by rw [hd];exact one_ne_zero),hd]
      simp

variable {r : ℝ} {w : (V) → ℝ} {g : (V) → ℂ}
open Real

theorem circle_swap (μ : Measure (V)) [μ.IsAddHaarMeasure]
    (hw : Test w) (hg : Continuous g) (x : V) :
    (∫ t, circleAverage (fun z => w t • g (x - z • t)) 0 1 ∂μ) =
      circleAverage (fun z => ∫ t, w t • g (x - z • t) ∂μ) 0 1 := by
  let H (t : V) (s : ℝ) := w t • g (x - circleMap 0 1 s • t)
  let T := tsupport w
  have hc : Continuous (Function.uncurry H) := by
    exact (hw.cont.comp continuous_fst).smul (hg.comp (continuous_const.sub
      (((continuous_circleMap _ _).comp continuous_snd).smul continuous_fst)))
  have ht : IntegrableOn (Function.uncurry H) (T ×ˢ Ioc (0:ℝ) (2*π)) (μ.prod MeasureTheory.volume) :=
    (hc.continuousOn.integrableOn_compact
      (hw.compact.isCompact.prod isCompact_Icc)).mono_set (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
  rw [IntegrableOn,← Measure.prod_restrict] at ht
  have hi : Integrable (Function.uncurry H) (μ.prod (MeasureTheory.volume.restrict (Ioc (0:ℝ) (2*π)))) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := T ×ˢ univ) ?_ ?_
    · rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ]
    intro t h
    have hz : w t.1 = 0 := not_not.mp fun h' => h ⟨subset_tsupport _ h',trivial⟩
    simp [Function.uncurry,H,hz]
  simp only [circleAverage,intervalIntegral.integral_of_le (show 0 ≤ 2*π by positivity)]
  rw [integral_smul]
  exact congrArg ((2*π)⁻¹ • ·) (integral_integral_swap hi)

theorem radial_mean (μ : Measure (V)) [μ.IsAddHaarMeasure]
    (hr : 0 < r) (hg : Continuous g) (x : V)
    (hd : ∀ z ∈ ball x r, DifferentiableAt ℂ g z) :
    average μ (mollifier μ r) g x = g x := by
  let w := mollifier μ r
  have hw := mollifier_unit μ r hr
  have he (t : V) : circleAverage (fun z => w t • g (x - z • t)) 0 1 = w t • g x := by
    by_cases h : w t = 0
    · simp [h,circleAverage_const]
    have ht : ‖t‖ < r := by simpa [mem_ball] using hw.support h
    have H : DiffContOnCl ℂ (fun z : ℂ => w t • g (x - z • t)) (ball 0 |(1:ℝ)|) := by
      refine ⟨fun z hz => ?_,continuous_const.smul (hg.comp
        (continuous_const.sub (continuous_id.smul continuous_const))) |>.continuousOn⟩
      have hb : x - z • t ∈ ball x r := by
        rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul]
        have hl : ‖z‖ < 1 := by simpa [mem_ball] using hz
        exact (mul_le_of_le_one_left (norm_nonneg t) hl.le).trans_lt ht
      exact (((hd _ hb).comp z ((differentiableAt_const x).sub
        (differentiableAt_id.smul_const t))).const_smul (w t)).differentiableWithinAt
    simpa using H.circleAverage
  have hi : circleAverage (fun z : ℂ => ∫ t, w t • g (x - z • t) ∂μ) 0 1 =
      average μ w g x := by
    rw [← circleAverage_const (average μ w g x) 0 1]
    apply circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
    rw [average_apply,← integral_rotate μ hn (fun t => w t • g (x-t))]
    simp only [w,rotate_kernel μ r z hn]
  rw [← hi,← circle_swap μ hw.test hg x]
  change (∫ t, circleAverage (fun z => w t • g (x - z • t)) 0 1 ∂μ) = g x
  simp only [he,integral_smul_const,show (∫ t, w t ∂μ) = 1 from hw.mass,one_smul]

end Limits

end
end ConjectureE.BrauerGeometry.Surface
