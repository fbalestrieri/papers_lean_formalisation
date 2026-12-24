import ConjectureE.BrauerGeometry.SurfaceHolomorphic
import ConjectureE.BrauerGeometry.PicardCocycle
import Mathlib.Topology.TietzeExtension

/-! # Smoothness from holomorphy along complex arcs -/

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
open Lefschetz.Cartan
variable {U : Set (V)} {x : V} {r : ℝ} {g : (V) → ℂ}
open Real

theorem arc_mean (μ : Measure (V)) [μ.IsAddHaarMeasure]
    (hr : 0 < r) (hg : Continuous g) (x : V)
    (hd : Hol (eucl (V)) g (ball x r)) :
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
      have ha : AnalyticAt ℂ (fun u : ℂ => x - u • t) z :=
        analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
      exact (((hd _ hb).analytic (c := fun u : ℂ => x - u • t) (z := z) ha rfl).differentiableAt.const_smul
        (w t)).differentiableWithinAt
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

theorem local_continuous (ho : IsOpen U) (hg : Hol (eucl (V)) g U) (hx : x ∈ U) :
    ∃ f : (V) → ℂ, Continuous f ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let W := closedBall x r
  have hc : Continuous (W.restrict g) := (hg.continuousOn.mono h).restrict
  obtain ⟨a,ha⟩ := ContinuousMap.exists_restrict_eq (s := W) isClosed_closedBall
    ⟨_,Complex.continuous_re.comp hc⟩
  obtain ⟨b,hb⟩ := ContinuousMap.exists_restrict_eq (s := W) isClosed_closedBall
    ⟨_,Complex.continuous_im.comp hc⟩
  refine ⟨fun v => (a v : ℂ) + b v * J,by fun_prop,?_⟩
  filter_upwards [closedBall_mem_nhds x hr] with y hy
  have ea : a y = (g y).re := DFunLike.congr_fun ha ⟨y,hy⟩
  have eb : b y = (g y).im := DFunLike.congr_fun hb ⟨y,hy⟩
  rw [ea,eb,Complex.re_add_im]

theorem arc_smooth (ho : IsOpen U) (hg : Hol (eucl (V)) g U) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ g x := by
  obtain ⟨f,hf,he⟩ := local_continuous ho hg hx
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) he)
  have hh : Hol (eucl (V)) f (ball x r) :=
    (hg.mono (fun _ hz => (h hz).1)).congr isOpen_ball fun _ hz => (h hz).2.symm
  let μ : Measure (V) := MeasureTheory.volume
  have ev : f =ᶠ[𝓝 x] average μ (mollifier μ (r/2)) f := by
    filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
    refine (arc_mean μ (half_pos hr) hf _ (hh.mono ?_)).symm
    intro z hz
    rw [mem_ball]
    exact (dist_triangle z y x).trans_lt
      ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hy)).trans_eq (add_halves r))
  have hw := (mollifier_unit μ _ (half_pos hr)).test
  have hs : ContDiff ℝ ∞ (average μ (mollifier μ (r/2)) f) :=
    hw.compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hw.smooth hf.locallyIntegrable
  exact hs.contDiffAt.congr_of_eventuallyEq (he.symm.trans ev)

theorem arc_complex (ho : IsOpen U) (hg : Hol (eucl (V)) g U) (hx : x ∈ U) :
    DifferentiableAt ℂ g x := by
  have hd := (arc_smooth ho hg hx).differentiableAt (by simp)
  apply differentiate_complex hd.hasFDerivAt
  intro v
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let c (z : ℂ) := x + L z
  have hc : c 0 = x := by simp [c]
  have ha := ((hg x hx).analytic (c := c) (z := 0)
    (analyticAt_const.add (L.analyticAt _)) hc).differentiableAt
  have hL : HasFDerivAt c (L.restrictScalars ℝ) 0 :=
    (L.restrictScalars ℝ).hasFDerivAt.const_add x
  have h : HasFDerivAt (g ∘ c) ((fderiv ℝ g x).comp (L.restrictScalars ℝ)) 0 :=
    (show HasFDerivAt g (fderiv ℝ g x) (c 0) by rw [hc]; exact hd.hasFDerivAt).comp 0 hL
  have e (b : ℂ) : fderiv ℂ (g ∘ c) 0 b = fderiv ℝ g x (b • v) :=
    DFunLike.congr_fun ((ha.fderiv_restrictScalars ℝ).symm.trans h.fderiv) b
  have eq := map_smul (fderiv ℂ (g ∘ c) 0) J (1 : ℂ)
  rw [e,e,smul_eq_mul,mul_one,one_smul] at eq
  exact eq

theorem arc_of_complex (ho : IsOpen U) (hg : ∀ x ∈ U, DifferentiableAt ℂ g x) :
    Hol (eucl (V)) g U := by
  intro x hx
  refine ⟨(hg _ hx).continuousAt,?_⟩
  rintro c z hc rfl
  change AnalyticAt ℂ c z at hc
  change AnalyticAt ℂ (g ∘ c) z
  have he : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ (g ∘ c) u := by
    filter_upwards [hc.eventually_analyticAt,hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hx)]
      with u hu hv using (hg _ hv).comp u hu.differentiableAt
  exact DifferentiableOn.analyticAt
    (f := g ∘ c) (s := {w | DifferentiableAt ℂ (g ∘ c) w})
    (fun _ hw => DifferentiableAt.differentiableWithinAt hw) he

end Limits

end
end ConjectureE.BrauerGeometry.Surface
