import ConjectureE.GeometricCohomology.DeRham.Coordinates
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Smooth dependence of integration over a fixed interval -/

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

open Set MeasureTheory Metric
namespace Tube

variable [FiniteDimensional ℝ E] {S : Set E} {t : ℝ} {w : ℝ × E → F}

abbrev Along (S : Set E) (w : ℝ × E → F) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, ContDiffAt ℝ ∞ w (t,z)

def spatial (w : ℝ × E → F) (z : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ w z).comp (.inr ℝ ℝ E)

def integral (w : ℝ × E → F) (x : E) := ∫ t : ℝ in 0..1, w (t,x)

omit [FiniteDimensional ℝ E] in
theorem Along.dx (hw : Along S w) : Along S (spatial w) := by
  intro t ht x hx
  exact ((hw t ht x hx).fderiv_right (m := ∞) le_rfl).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ ℝ E))

omit [FiniteDimensional ℝ E] in
theorem Along.time (hw : Along S w) (hz : z ∈ S) :
    ContinuousOn (fun t => w (t,z)) (uIcc (0 : ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  intro t ht
  exact ((hw t ht z hz).continuousAt.comp (f := fun u => (u,z)) (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt

omit [FiniteDimensional ℝ E] in
theorem Along.differential (hw : Along S w) (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ S) :
    HasFDerivAt (fun x => w (t,x)) (spatial w (t,z)) z := by
  have h : HasFDerivAt (fun x : E => (t,x)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact ((hw t ht z hz).differentiableAt (by simp)).hasFDerivAt.comp z h

theorem Along.derivative (hw : Along S w) (ho : IsOpen S) (hz : z ∈ S) :
    HasFDerivAt (integral w) (integral (spatial w) z) z := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  have hc : ContinuousOn (spatial w) (Icc (0 : ℝ) 1 ×ˢ closedBall z r) :=
    fun p hp => (hw.dx p.1 hp.1 p.2 (h hp.2)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall z r)).exists_bound_of_continuousOn hc
  have hi : uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by rw [uIoc_of_le zero_le_one];exact Ioc_subset_Icc_self
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u t => w (t,u)) (F' := fun u t => spatial w (t,u))
    (bound := fun _ => M) (closedBall_mem_nhds z hr)
    ((ho.eventually_mem hz).mono fun _ hv =>
      ((hw.time hv).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hw.time hz).intervalIntegrable
    (((hw.dx.time hz).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (ae_of_all _ fun t ht u hu => hM (t,u) ⟨hi ht,hu⟩)
      intervalIntegrable_const
      (ae_of_all _ fun _ ht _ hu => hw.differential (hi ht) (h hu))

theorem Along.smooth_order (hw : Along S w) (ho : IsOpen S) (hz : z ∈ S) (n : ℕ) :
    ContDiffAt ℝ n (integral w) z := by
  induction n generalizing F with
  | zero =>
    exact contDiffAt_zero.mpr ⟨S,ho.mem_nhds hz,fun _ hu =>
      (hw.derivative ho hu).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨integral (spatial w),⟨S,ho.mem_nhds hz,fun _ hu => hw.derivative ho hu⟩,
      ih hw.dx⟩

theorem Along.smooth (hw : Along S w) (ho : IsOpen S) (hz : z ∈ S) :
    ContDiffAt ℝ ∞ (integral w) z :=
  contDiffAt_infty.mpr (hw.smooth_order ho hz)

end Tube
end DeRham

end
end ConjectureE.GeometricCohomology
