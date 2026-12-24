import ConjectureE.GeometricCohomology.DeRham.Differential
import ConjectureE.GeometricCohomology.DeRham.Homotopy

/-! # The Poincaré lemma on convex subsets -/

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

variable {f : E → Alt E (n+1)} {c : E}

def radial (c : E) (p : ℝ × E) : E := p.1 • p.2 + (1 - p.1) • c

omit [FiniteDimensional ℝ E] in
theorem radial_smooth (c : E) : ContDiff ℝ ∞ (radial c) := by
  unfold radial
  fun_prop

omit [FiniteDimensional ℝ E] in
theorem radial_mem (hs : Convex ℝ S) (hc : c ∈ S) (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ S) :
    radial c (t,z) ∈ S :=
  hs hz hc ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel ..)

theorem radial_along (hs : Convex ℝ S) (hc : c ∈ S)
    (hf : ∀ u ∈ S, ContDiffAt ℝ ∞ f u) :
    Along S (pull (radial c) f) :=
  fun _ ht _ hz => smooth_pull (hf _ (radial_mem hs hc ht hz)) (radial_smooth c).contDiffAt

theorem end_trace (f : E → Alt E (n+1)) (c z : E) (t : ℝ) :
    trace E (n+1) (pull (radial c) f (t,z)) =
      (f (radial c (t,z))).compContinuousLinearMap (t • ContinuousLinearMap.id ℝ E) := by
  have he : (fderiv ℝ (radial c) (t,z)).comp (horizontal E) = t • ContinuousLinearMap.id ℝ E := by
    have H : HasFDerivAt (fun v => radial c (t,v)) (t • ContinuousLinearMap.id ℝ E) z :=
      ((hasFDerivAt_id z).const_smul t).add_const ((1 - t) • c)
    have h : HasFDerivAt (fun x : E => (t,x)) (horizontal E) z :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact (((radial_smooth c).differentiable (by simp) _).hasFDerivAt.comp z h).unique H
  rw [← he]
  rfl

theorem radial_zero (f : E → Alt E (n+1)) (c z : E) :
    trace E (n+1) (pull (radial c) f (0,z)) = 0 := by
  rw [end_trace,zero_smul]
  ext v
  exact (f _).map_coord_zero 0 rfl

theorem radial_one (f : E → Alt E (n+1)) (c z : E) :
    trace E (n+1) (pull (radial c) f (1,z)) = f z := by
  rw [end_trace,one_smul,show radial c (1,z) = z by simp [radial]]
  rfl

theorem poincare (ho : IsOpen S) (hs : Convex ℝ S) (hc : c ∈ S)
    (hf : ∀ u ∈ S, ContDiffAt ℝ ∞ f u) (hd : ∀ u ∈ S, extDeriv f u = 0) :
    ∃ g : E → Alt E n, (∀ u ∈ S, ContDiffAt ℝ ∞ g u) ∧ ∀ u ∈ S, extDeriv g u = f u := by
  have h := radial_along hs hc hf
  refine ⟨_,fun _ hz => primitive_smooth h ho hz,fun u hu => ?_⟩
  have hv (t) (ht : t ∈ Icc (0 : ℝ) 1) : extDeriv (pull (radial c) f) (t,u) = 0 := by
    have hm := radial_mem hs hc ht hu
    unfold pull
    rw [extDeriv_pullback ((hf _ hm).differentiableAt (by simp))
      (radial_smooth c).contDiffAt smooth_two, hd _ hm]
    rfl
  rw [primitive_d h ho hu hv,radial_zero,radial_one,sub_zero]

end Tube
end DeRham

end
end ConjectureE.GeometricCohomology
