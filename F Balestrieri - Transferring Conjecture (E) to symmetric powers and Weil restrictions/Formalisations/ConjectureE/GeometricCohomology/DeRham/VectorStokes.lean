import ConjectureE.GeometricCohomology.DeRham.Coordinates
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Compactly supported Stokes formula in vector spaces -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X Y Z : TopCat.{0}} {n m : ℕ}

variable {a : Atlas E X} {U V W : Opens X} {x y : X} {z : E}

open Metric
variable [FiniteDimensional ℝ E]

open Set MeasureTheory
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

variable {f : E → ℝ} {w : E → Alt E n}

omit [FiniteDimensional ℝ E] in
theorem line_integrable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : E) :
    Integrable (fun x => fderiv ℝ f x v) μ :=
  ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    ((hc.fderiv ℝ).comp_left (g := fun h : E →L[ℝ] ℝ => h v) rfl)

theorem line_total (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : E) :
    ∫ x, fderiv ℝ f x v ∂μ = 0 := by
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := fun _ => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa only [one_mul] using line_integrable (μ := μ) hf hc v)
    (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport (μ := μ) hc)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hf.differentiable (by simp) _)
  simpa using he

omit [MeasurableSpace E] [BorelSpace E] in
theorem smooth_test (hw : ContDiff ℝ ∞ w) (u : Fin n → E) :
    ContDiff ℝ ∞ (fun x => w x u) :=
  contDiff_iff_contDiffAt.mpr fun _ => smooth_eval hw.contDiffAt
    (contDiffAt_const (c := u))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem compact_test (hc : HasCompactSupport w) (u : Fin n → E) :
    HasCompactSupport (fun x => w x u) :=
  hc.comp_left (g := fun g : Alt E n => g u) rfl

theorem stokes_vector_space (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (u : Fin (n+1) → E) :
    ∫ x, extDeriv w x u ∂μ = 0 := by
  let f (i : Fin (n+1)) (x : E) := w x (i.removeNth u)
  let c (i : Fin (n+1)) := ((-1 : ℤ) ^ i.val : ℤ)
  have he (x : E) : extDeriv w x u =
      ∑ i, (c i : ℝ) * fderiv ℝ (f i) x (u i) := by
    rw [extDeriv_apply (hw.differentiable (by simp) x)]
    exact Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ (c i) _).symm
  have hd (i) : ContDiff ℝ ∞ (f i) := smooth_test hw _
  have hs (i) : HasCompactSupport (f i) := compact_test hc _
  simp_rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => by
      rw [integral_const_mul,line_total (hd i) (hs i),mul_zero]
  · exact fun i _ => (line_integrable (hd i) (hs i) _).const_mul _

end DeRham

end
end ConjectureE.GeometricCohomology
