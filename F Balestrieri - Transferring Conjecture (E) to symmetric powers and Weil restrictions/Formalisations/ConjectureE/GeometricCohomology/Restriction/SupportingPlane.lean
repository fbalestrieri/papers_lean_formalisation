import ConjectureE.GeometricCohomology.Restriction.UpperCharts
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # A strict supporting-plane estimate from the Hessian -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Weak
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

open Support

open Filter Topology Metric
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : M → ℝ} {a v : M}

abbrev Hess (f : M → ℝ) (x : M) := fderiv ℝ (fderiv ℝ f) x

theorem affine_derivative (a v : M) (t : ℝ) :
    HasDerivAt (fun s : ℝ => a + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add a

theorem strict_support
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (a + t • v))
    (hh : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Hess f (a + t • v) v v) :
    f a + fderiv ℝ f a v < f (a+v) := by
  let p (t : ℝ) := a + t • v
  let g (t : ℝ) := f (p t)
  let d₁ (t : ℝ) := fderiv ℝ f (p t) v
  let d₂ (t : ℝ) := Hess f (p t) v v
  have hd (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt g (d₁ t) t :=
    ((hc t ht).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (affine_derivative a v t)
  have he (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt d₁ (d₂ t) t := by
    have H := ((hc t ht).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have h := H.hasFDerivAt.comp_hasDerivAt t (affine_derivative a v t)
    simpa only [map_zero,add_zero] using h.clm_apply (hasDerivAt_const t v)
  have hs : StrictMonoOn d₁ (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := d₂) (convex_Icc _ _)
      (fun t ht => (he _ ht).continuousAt.continuousWithinAt)
      (fun t ht => (he _ (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hh t (interior_subset ht))
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope g d₁ (show (0 : ℝ) < 1 by norm_num)
    (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun t ht => hd _ (Set.Ioo_subset_Icc_self ht))
  have h := hs (Set.left_mem_Icc.mpr zero_le_one) (Set.Ioo_subset_Icc_self ht) ht.1
  rw [ht'] at h
  simp only [g,d₁,p,sub_zero,div_one,zero_smul,add_zero,one_smul] at h
  linarith

theorem affine_support
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (a + t • v))
    (hh : v ≠ 0 → ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Hess f (a + t • v) v v) :
    f a + fderiv ℝ f a v ≤ f (a+v) := by
  by_cases h : v = 0
  · rw [h,map_zero,add_zero,add_zero]
  exact (strict_support hc (hh h)).le

theorem convex_of_support {U : Set M} (hU : Convex ℝ U)
    (h : ∀ a ∈ U, ∃ d : M →L[ℝ] ℝ, ∀ b ∈ U, f a + d (b-a) ≤ f b) :
    ConvexOn ℝ U f := by
  refine ⟨hU,?_⟩
  intro x hx y hy a b ha hb he
  let z := a • x + b • y
  obtain ⟨d,hd⟩ := h z (hU hx hy ha hb he)
  have he' : a * d (x-z) + b * d (y-z) = 0 := by
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add,smul_sub,smul_sub,
      sub_add_sub_comm,← add_smul,he,one_smul,show a • x + b • y = z from rfl,sub_self,map_zero]
  have h₁ := mul_le_mul_of_nonneg_left (hd x hx) ha
  have h₂ := mul_le_mul_of_nonneg_left (hd y hy) hb
  change f z ≤ a * f x + b * f y
  linarith [congrArg (· * f z) he]

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
