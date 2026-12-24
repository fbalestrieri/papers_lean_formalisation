import ConjectureE.GeometricCohomology.DeRham.Orientation
import ConjectureE.GeometricCohomology.DeRham.VectorStokes

/-! # Integration against a smooth partition of unity -/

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

variable [CompactSpace X] {w : Form a ⊤ n}

theorem coefficient_integrable (b : Basis (Fin n) ℝ E) (hw : tsupport w.val ⊆ (a.chart x).target) :
    Integrable (coefficient b x w) μ :=
  (smooth_test (smooth_present hw) b).continuous.integrable_of_hasCompactSupport
    (compact_test (compact_present hw).1 b)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompactSpace X] in
theorem coefficient_part (b : Basis (Fin n) ℝ E) (π : Partition a) (i x : X)
    (w : Form a ⊤ n) (z : E) :
    coefficient b x (part π i w) z = π.f i (a.chart x z) * coefficient b x w z := by
  by_cases hz : z ∈ (a.chart x).source
  · rw [coefficient,coefficient,present_mem _ hz,present_mem _ hz]
    rfl
  · simp [coefficient,present_zero _ hz]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompactSpace X] in
def functional (b : Basis (Fin n) ℝ E) (a : Atlas E X) (x : X) (z : E) :
    Form a ⊤ n →ₗ[ℝ] ℝ where
  toFun w := coefficient b x w z
  map_add' u v := by
    by_cases hz : z ∈ (a.chart x).source
    · simp only [coefficient,present_mem _ hz]
      rfl
    simp [coefficient,present_zero _ hz]
  map_smul' c w := by
    by_cases hz : z ∈ (a.chart x).source
    · simp only [coefficient,present_mem _ hz]
      rfl
    simp [coefficient,present_zero _ hz]

variable (b : Basis (Fin n) ℝ E) (π : Partition a)
    (hπ : ∀ i, tsupport (π.f i) ⊆ (a.chart i).target)

def pieceIntegral (b : Basis (Fin n) ℝ E) (π : Partition a)
    (hπ : ∀ i, tsupport (π.f i) ⊆ (a.chart i).target) (μ : Measure E) [μ.IsAddHaarMeasure] (i : X) :
    Form a ⊤ n →ₗ[ℝ] ℝ where
  toFun w := integralAt μ b i (part π i w)
  map_add' u v := by
    have hu := coefficient_integrable (μ := μ) b ((support_part π i u).trans (hπ i))
    have hv := coefficient_integrable (μ := μ) b ((support_part π i v).trans (hπ i))
    rw [integralAt,integralAt,integralAt,← integral_add hu hv]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [coefficient_part]
      rw [
        show coefficient b i (u+v) z = _ from map_add (functional b a i z) u v,mul_add]
      rfl
  map_smul' c w := by
    change integralAt μ b i (part π i (c • w)) = c • integralAt μ b i (part π i w)
    rw [integralAt,integralAt,← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [coefficient_part]
      rw [
        show coefficient b i (c • w) z = _ from map_smul (functional b a i z) c w,
        mul_smul_comm]
      rfl

include hπ in
theorem integralAt_sum (ha : a.Oriented) (hw : tsupport w.val ⊆ (a.chart x).target) :
    (∑ i ∈ π.indices, integralAt μ b i (part π i w)) = integralAt μ b x w := by
  have he (i) : integralAt μ b i (part π i w) = integralAt μ b x (part π i w) :=
    integralAt_change ha b ((support_part π i w).trans (hπ i))
      ((support_part_right π i w).trans hw)
  simp_rw [he,integralAt]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [coefficient_part,← Finset.sum_mul,π.total,one_mul]
  · exact fun i _ => coefficient_integrable b ((support_part_right π i w).trans hw)

end DeRham

end
end ConjectureE.GeometricCohomology
