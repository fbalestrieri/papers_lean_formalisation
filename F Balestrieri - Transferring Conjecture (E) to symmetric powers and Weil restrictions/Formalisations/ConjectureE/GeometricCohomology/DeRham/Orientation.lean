import ConjectureE.GeometricCohomology.DeRham.LocalSupport
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Oriented integration and changes of coordinates -/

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

/-- The selected charts induce a common orientation. -/
def Atlas.Oriented (a : Atlas E X) : Prop :=
  ∀ x y z, z ∈ (a.chart x).source → a.chart x z ∈ (a.chart y).target →
    0 < (fderiv ℝ (a.transition x y) z).det

def coefficient (b : Basis (Fin n) ℝ E) (x : X) (w : Form a ⊤ n) (z : E) :=
  present x w z b

def integralAt (μ : Measure E) (b : Basis (Fin n) ℝ E) (x : X) (w : Form a ⊤ n) :=
  ∫ z : E, coefficient b x w z ∂μ

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem coefficient_det (b : Basis (Fin n) ℝ E) (L : E →L[ℝ] E) (u : Alt E n) :
    u.compContinuousLinearMap L b = L.det * u b := by
  change u.toAlternatingMap (⇑L.toLinearMap ∘ b) = L.det * u b
  rw [AlternatingMap.eq_smul_basis_det b u.toAlternatingMap,AlternatingMap.smul_apply,
    b.det_comp,b.det_self,mul_one,smul_eq_mul,mul_comm]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem coefficient_change (ha : a.Oriented) (b : Basis (Fin n) ℝ E) (w : Form a ⊤ n)
    (hx : z ∈ (a.chart x).source) (hy : a.chart x z ∈ (a.chart y).target) :
    coefficient b x w z =
      |(fderiv ℝ (a.transition x y) z).det| • coefficient b y w (a.transition x y z) := by
  rw [coefficient,coefficient,present_mem w hx,present_mem w (a.change_mem hy),
    a.inChart_change _ hx hy,pull,coefficient_det,abs_of_pos (ha x y z hx hy),smul_eq_mul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem coefficient_zero (b : Basis (Fin n) ℝ E) {w : Form a ⊤ n}
    (hy : tsupport w.val ⊆ (a.chart y).target)
    (ht : z ∉ ((a.chart x).trans (a.chart y).symm).source) :
    coefficient b x w z = 0 := by
  by_cases hx : z ∈ (a.chart x).source
  · rw [coefficient,present_vanish w (fun hm => ht ⟨hx,hy hm⟩)]
    rfl
  rw [coefficient,present_zero w hx]
  rfl

theorem integralAt_change (ha : a.Oriented) (b : Basis (Fin n) ℝ E) {w : Form a ⊤ n}
    (hx : tsupport w.val ⊆ (a.chart x).target) (hy : tsupport w.val ⊆ (a.chart y).target) :
    integralAt μ b x w = integralAt μ b y w := by
  let e := (a.chart x).trans (a.chart y).symm
  have he (z) (hz : z ∈ e.source) : HasFDerivAt e (fderiv ℝ (a.transition x y) z) z :=
    ((a.smooth x y z hz.1 hz.2).differentiableAt (by simp)).hasFDerivAt
  have hl (z) (hz : z ∉ e.source) : coefficient b x w z = 0 :=
    coefficient_zero b hy hz
  have hr (z) (hz : z ∉ e.target) : coefficient b y w z = 0 :=
    coefficient_zero b hx hz
  rw [integralAt,integralAt,← setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hr,
    integral_target_eq_integral_abs_det_fderiv_smul μ he]
  exact setIntegral_congr_fun e.open_source.measurableSet
    fun _ hz => coefficient_change ha b w hz.1 hz.2

end DeRham

end
end ConjectureE.GeometricCohomology
