import ConjectureE.GeometricCohomology.Jets.LocalSquare

/-! # Smooth linear operators on forms of order zero -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 250000
set_option maxRecDepth 3500

namespace Smoothing

open MeasureTheory Topology Filter Metric Set
open scoped ContDiff Convolution Topology
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

open DeRham TopologicalSpace Module
open scoped Pointwise
variable {X : TopCat.{0}} {a : Atlas E X} {x : X} {n m k : ℕ}

local instance formGroup (n : ℕ) : AddCommGroup (Form a ⊤ n) := inferInstance
local instance altGroup (n : ℕ) : NormedAddCommGroup (Alt E n) := inferInstance
local instance altSpace (n : ℕ) : NormedSpace ℝ (Alt E n) := inferInstance

/-- A fibrewise smooth linear transformation of differential forms. -/
structure Multiplier (a : Atlas E X) (n m : ℕ) where
  act : Form a ⊤ n →ₗ[ℝ] Form a ⊤ m
  coeff : X → E → Alt E n →L[ℝ] Alt E m
  smooth : ∀ x z, z ∈ (a.chart x).source → ContDiffAt ℝ ∞ (coeff x) z
  equation : ∀ (u : Form a ⊤ n) x z, z ∈ (a.chart x).source →
    a.inChart (act u).val x z = coeff x z (a.inChart u.val x z)

namespace Multiplier

variable (A : Multiplier a n m) {ι : Type} {l : Filter ι} {u : ι → Form a ⊤ n}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem value (w : Form a ⊤ n) (x : X) :
    (A.act w).val x = A.coeff x (a.centre x) (w.val x) := by
  simpa only [a.inChart_centre] using A.equation w x _ (a.centre_mem x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem support (w : Form a ⊤ n) : tsupport (A.act w).val ⊆ tsupport w.val := by
  apply closure_mono
  intro x hx h
  exact hx (by rw [A.value,h,map_zero])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem apply_part (b : DeRham.Partition a) (x : X) (w : Form a ⊤ n) :
    A.act (part b x w) = part b x (A.act w) := by
  apply Subtype.ext
  funext y
  rw [A.value,part_value,part_value,A.value,map_smul]

omit [FiniteDimensional ℝ E] in
theorem small (h : Small μ l u) : Small μ l (fun i => A.act (u i)) := by
  intro x K hc hx
  have ht : ContinuousOn (A.coeff x) K :=
    fun z hz => (A.smooth x z (hx hz)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f := A.coeff x) ht
  have he := (h x K hc hx).const_mul (B^2)
  rw [mul_zero] at he
  refine squeeze_zero (fun _ => local_nonneg _ _ _ _) ?_ he
  intro i
  unfold localSquare
  rw [← integral_const_mul]
  apply setIntegral_mono_on (chart_integrable _ hc hx)
    ((chart_integrable _ hc hx).const_mul _) hc.measurableSet
  intro z hz
  dsimp only
  rw [A.equation _ _ _ (hx hz),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((A.coeff x z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB z hz) (norm_nonneg _))) 2

omit [FiniteDimensional ℝ E] in
theorem cauchy (h : LocalCauchy μ l u) : LocalCauchy μ l (fun i => A.act (u i)) := by
  unfold LocalCauchy
  have he : (fun z : ι × ι => A.act (u z.1) - A.act (u z.2)) =
      (fun z : ι × ι => A.act (u z.1 - u z.2)) := funext fun _ => (A.act.map_sub _ _).symm
  rw [he]
  exact A.small h

def one (a : Atlas E X) (n : ℕ) : Multiplier a n n where
  act := LinearMap.id
  coeff := fun _ _ => ContinuousLinearMap.id ℝ _
  smooth := fun _ _ _ => contDiffAt_const
  equation := fun _ _ _ _ => rfl

variable (b : DeRham.Partition a) (i : X)

def cut (n : ℕ) : Multiplier a n n where
  act := {
    toFun := part b i
    map_add' := by
      intro u v
      apply Subtype.ext
      funext y
      exact smul_add (b.f i y) (u.val y) (v.val y)
    map_smul' := by
      intro c u
      apply Subtype.ext
      funext y
      exact smul_comm (b.f i y) c (u.val y) }
  coeff := fun x z => b.f i (a.chart x z) • ContinuousLinearMap.id ℝ _
  smooth := fun x z hz => (b.smooth i x z hz).smul contDiffAt_const
  equation := fun _ _ _ _ => rfl

abbrev exterior (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    (E →L[ℝ] Alt E n) →L[ℝ] Alt E (n+1) :=
  ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ

/-- The order zero operator given by the derivative of the partition
function multiplying the form. -/
def comm (n : ℕ) : Multiplier a n (n+1) where
  act := (d a ⊤ n).comp (cut b i n).act - (cut b i (n+1)).act.comp (d a ⊤ n)
  coeff := fun x z => (exterior E n).comp
    (ContinuousLinearMap.smulRightL ℝ E (Alt E n) (fderiv ℝ (b.f i ∘ a.chart x) z))
  smooth := fun x z hz => contDiffAt_const.clm_comp
    (contDiffAt_const.clm_apply
      ((b.smooth i x z hz).fderiv_right (m := ∞) le_rfl))
  equation := by
    intro w x z hz
    change a.inChart (d a ⊤ n (part b i w)).val x z -
      b.f i (a.chart x z) • a.inChart (d a ⊤ n w).val x z = _
    rw [d_chart (part b i w) hz trivial,d_chart w hz trivial]
    change exterior E n (fderiv ℝ ((b.f i ∘ a.chart x) • a.inChart w.val x) z) -
      (b.f i ∘ a.chart x) z • exterior E n (fderiv ℝ (a.inChart w.val x) z) = _
    rw [fderiv_smul ((b.smooth i x z hz).differentiableAt (by simp))
      ((Form.smooth w x hz trivial).differentiableAt (by simp)),map_add,map_smul,add_sub_cancel_left]
    rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem comm_eq (w : Form a ⊤ n) : (comm b i n).act w =
    d a ⊤ n (part b i w) - part b i (d a ⊤ n w) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem comm_sum (w : Form a ⊤ n) :
    (∑ j ∈ b.indices, (comm b j n).act w) = 0 := by
  simp only [comm_eq,Finset.sum_sub_distrib,← map_sum]
  have hw : (∑ j ∈ b.indices, part b j w) = w := part_sum b w
  have hd : (∑ j ∈ b.indices, part b j (d a ⊤ n w)) = d a ⊤ n w := part_sum b _
  rw [hw,hd,sub_self]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem comm_support (w : Form a ⊤ n) :
    tsupport ((comm b i n).act w).val ⊆ tsupport (b.f i) :=
  support_sub ((support_d _).trans (support_part _ _ _)) (support_part _ _ _)

end Multiplier

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
