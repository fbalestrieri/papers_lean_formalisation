import ConjectureE.BrauerGeometry.SurfaceRadial

/-! # Cauchy–Riemann equations and regularity for a pair of closed one-forms -/

namespace ConjectureE.BrauerGeometry.Surface
noncomputable section

open GeometricCohomology GeometricCohomology.Jet.Smoothing GeometricCohomology.DeRham TopologicalSpace Module
open scoped ComplexConjugate ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

local notation "V" => Fin 2 → ℂ
local notation "J" => Complex.I
local notation "A" n:arg => Alt (V) n
attribute [local instance] formGroup altGroup altSpace

namespace Limits
open MeasureTheory Topology Filter Metric Set
open scoped ContDiff Convolution Topology Pointwise
open Regularity
variable {ι : Type} {l : Filter ι}
    {μ : Measure (V)} [μ.IsAddHaarMeasure] {U K : Set (V)}

theorem differentiate_complex {f : (V) → ℂ} {z : V} {L : (V) →L[ℝ] ℂ}
    (h : HasFDerivAt f L z) (hc : ∀ v, L (J • v) = J • L v) :
    DifferentiableAt ℂ f z := by
  let T : (V) →L[ℂ] ℂ :=
    { toFun := L
      map_add' := map_add L
      map_smul' := by
        intro c v
        change L (c • v) = c • L v
        rw [← Complex.re_add_im c,add_smul,add_smul,mul_smul,mul_smul,
          Complex.coe_smul,Complex.coe_smul,Complex.coe_smul,Complex.coe_smul,
          map_add,map_smul,map_smul,hc]
      cont := L.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := T) h rfl).differentiableAt

def component (x : V) : A 1 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousAlternatingMap.apply ℝ (V) ℝ ![x]) -
    J • Complex.ofRealCLM.comp (ContinuousAlternatingMap.apply ℝ (V) ℝ ![J • x])

theorem component_re (x : V) (u : A 1) : (component x u).re = u ![x] := by
  change ((u ![x] : ℂ) - J * (u ![J • x] : ℂ)).re = _
  simp

theorem component_im (x : V) (u : A 1) : (component x u).im = -u ![J • x] := by
  change ((u ![x] : ℂ) - J * (u ![J • x] : ℂ)).im = _
  simp

def Both (f : (V) → A 1) (z : V) : Prop :=
  extDeriv f z = 0 ∧ extDeriv (twist 1 ∘ f) z = 0

theorem derivative_symm {f : (V) → A 1} {z : V} (hd : extDeriv f z = 0) (u v : V) :
    fderiv ℝ f z u ![v] = fderiv ℝ f z v ![u] := by
  apply sub_eq_zero.mp
  rw [← exterior_value]
  exact congrArg (fun q : A 2 => q ![u,v]) hd

theorem component_diff {f : (V) → A 1} {z : V} (hf : Differentiable ℝ f)
    (hd : Both f z) (x : V) : DifferentiableAt ℂ (component x ∘ f) z := by
  apply differentiate_complex ((component x).hasFDerivAt.comp z (hf z).hasFDerivAt)
  intro v
  have he (t : V) : fderiv ℝ f z (J • v) ![t] = fderiv ℝ f z v ![J • t] := by
    have H := derivative_symm hd.2 t v
    rw [((twist 1).hasFDerivAt.comp z (hf z).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,twist_one,twist_one] at H
    exact (derivative_symm hd.1 _ _).trans H
  apply Complex.ext
  · simp only [ContinuousLinearMap.comp_apply,component_re,smul_eq_mul,Complex.I_mul_re,
      component_im,neg_neg,he]
  · simp only [ContinuousLinearMap.comp_apply,component_im,smul_eq_mul,Complex.I_mul_im,
      component_re,he,J_sq,one_neg,neg_neg]

variable {f : (V) → A 1} {x : V} {r : ℝ}

theorem paired_mean (μ : Measure (V))
    [μ.IsAddHaarMeasure] (hr : 0 < r) (hf : Differentiable ℝ f)
    (hd : ∀ z ∈ ball x r, Both f z) :
    average μ (mollifier μ r) f x = f x := by
  ext v
  obtain ⟨x₀,rfl⟩ : ∃ t, v = ![t] := ⟨v 0,by funext i; fin_cases i; rfl⟩
  let L := component x₀
  have hL (u : A 1) : (L u).re = u ![x₀] := component_re _ _
  have he := radial_mean μ hr (L.continuous.comp hf.continuous) x
    (fun z hz => component_diff hf (hd z hz) x₀)
  rw [← hL,← hL,← Function.comp_apply (f := L) (g := f),← he]
  have hw := (mollifier_unit μ r hr).test
  have ht : Integrable (fun t => mollifier μ r t • f (x-t)) μ :=
    hw.compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hw.cont hf.continuous.locallyIntegrable x
  rw [average_apply,average_apply,← L.integral_comp_comm ht]
  simp only [map_smul,Function.comp_apply]

theorem paired_smooth (μ : Measure (V))
    [μ.IsAddHaarMeasure] (ho : IsOpen U) (hf : Differentiable ℝ f)
    (hd : ∀ z ∈ U, Both f z) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have he : f =ᶠ[𝓝 x] average μ (mollifier μ (r/2)) f := by
    filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
    refine (paired_mean μ (half_pos hr) hf fun z hz => hd z (h ?_)).symm
    rw [mem_ball]
    exact (dist_triangle z y x).trans_lt
      ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hy)).trans_eq (add_halves r))
  have hw := (mollifier_unit μ _ (half_pos hr)).test
  have hs : ContDiff ℝ ∞ (average μ (mollifier μ (r/2)) f) :=
    hw.compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hw.smooth hf.continuous.locallyIntegrable
  exact hs.contDiffAt.congr_of_eventuallyEq he

end Limits

end
end ConjectureE.BrauerGeometry.Surface
