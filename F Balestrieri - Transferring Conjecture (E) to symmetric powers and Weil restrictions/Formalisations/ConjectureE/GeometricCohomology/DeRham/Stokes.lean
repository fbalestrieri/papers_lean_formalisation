import ConjectureE.GeometricCohomology.DeRham.Pieces

/-! # Integration of top forms and Stokes on compact manifolds -/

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
variable [MeasurableSpace E] [BorelSpace E]

variable [CompactSpace X] [T2Space X] {w : Form a ⊤ n}

variable (ha : a.Oriented) (b : Basis (Fin n) ℝ E)

include ha in
theorem integral_exists :
    ∃ L : Form a ⊤ n →ₗ[ℝ] ℝ,
      ∀ (x : X) (w : Form a ⊤ n), tsupport w.val ⊆ (a.chart x).target →
        L w = integralAt b.addHaar b x w := by
  obtain ⟨π,hπ⟩ := chart_partition a
  refine ⟨∑ i ∈ π.indices, pieceIntegral b π hπ b.addHaar i,fun x w hw => ?_⟩
  rw [LinearMap.sum_apply]
  exact integralAt_sum b π hπ ha hw

def integral (ha : a.Oriented) (b : Basis (Fin n) ℝ E) :
    Form a ⊤ n →ₗ[ℝ] ℝ :=
  (integral_exists ha b).choose

theorem integral_eq (hw : tsupport w.val ⊆ (a.chart x).target) :
    integral ha b w = ∫ z, present x w z b ∂b.addHaar :=
  (integral_exists ha b).choose_spec x w hw

theorem integral_sum (π : Partition a) (hπ : ∀ i, tsupport (π.f i) ⊆ (a.chart i).target)
    (w : Form a ⊤ n) :
    integral ha b w = ∑ i ∈ π.indices, integralAt b.addHaar b i (part π i w) := by
  have he : ∑ i ∈ π.indices, part π i w = w := part_sum π w
  conv => lhs;rw [← he,map_sum]
  exact Finset.sum_congr rfl fun i _ => integral_eq ha b ((support_part π i w).trans (hπ i))

theorem stokes (b : Basis (Fin (n+1)) ℝ E) (w : Form a ⊤ n) :
    integral ha b (d a ⊤ n w) = 0 := by
  obtain ⟨π,hπ⟩ := chart_partition a
  have he : ∑ i ∈ π.indices, part π i w = w := part_sum π w
  rw [← he,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hs := (support_part π i w).trans (hπ i)
  rw [integral_eq ha b ((support_d _).trans hs),present_d hs]
  exact stokes_vector_space (smooth_present hs) (compact_present hs).1 _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompactSpace X] [T2Space X] in
theorem coefficient_value (w : Form a ⊤ n) (hz : z ∈ (a.chart x).source) :
    coefficient b x w z = (fderiv ℝ (a.transition x (a.chart x z)) z).det *
      w.val (a.chart x z) b := by
  rw [coefficient,present_mem w hz,Atlas.inChart,coefficient_det]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompactSpace X] [T2Space X] in
include ha in
theorem coefficient_nonneg (hw : ∀ x, 0 ≤ w.val x b) (x : X) :
    0 ≤ coefficient b x w := by
  intro z
  by_cases hz : z ∈ (a.chart x).source
  · rw [coefficient_value b w hz]
    exact mul_nonneg (ha _ _ _ hz (a.mem _)).le (hw _)
  rw [coefficient,present_zero _ hz]
  exact le_rfl

theorem integral_nonneg (hw : ∀ x, 0 ≤ w.val x b) : 0 ≤ integral ha b w := by
  obtain ⟨π,hπ⟩ := chart_partition a
  rw [integral_sum ha b π hπ]
  refine Finset.sum_nonneg fun i _ => MeasureTheory.integral_nonneg (f := coefficient b i (part π i w)) ?_
  intro z
  rw [coefficient_part]
  exact mul_nonneg (π.nonneg i _) (coefficient_nonneg ha b hw i z)

end DeRham

end
end ConjectureE.GeometricCohomology
