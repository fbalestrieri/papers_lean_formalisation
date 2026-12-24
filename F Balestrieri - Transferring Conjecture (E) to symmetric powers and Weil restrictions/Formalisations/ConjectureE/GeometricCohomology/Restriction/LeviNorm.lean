import ConjectureE.GeometricCohomology.Restriction.HessianTest
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Levi positivity for the squared norm of a holomorphic immersion -/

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

open Filter Topology
open scoped RealInnerProductSpace
variable {M V : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedSpace ℝ M]
    [IsScalarTower ℝ ℂ M] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [InnerProductSpace ℝ V] [IsScalarTower ℝ ℂ V]
    {g : M → V}

theorem first_norm {x : M} (h : DifferentiableAt ℂ g x) (v : M) :
    fderiv ℝ (fun y => ‖g y‖ ^ 2) x v = 2 * ⟪g x,fderiv ℂ g x v⟫ := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).norm_sq.fderiv]
  simp [two_mul]

theorem second_norm (hc : ContDiffAt ℂ 2 g 0) (v : M) :
    Hess (fun y => ‖g y‖ ^ 2) 0 v v =
      2 * (⟪g 0,fderiv ℂ (fderiv ℂ g) 0 v v⟫ + ‖fderiv ℂ g 0 v‖ ^ 2) := by
  let f (y : M) := ‖g y‖ ^ 2
  have hd : ContDiffAt ℝ 2 f 0 := (hc.restrict_scalars ℝ).norm_sq ℝ
  have h₁ := ((hd.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const v (0 : M))
  have hg := (hc.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ
  have h₂ := ((hc.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const v (0 : M))
  have h₃ := (hg.inner ℝ (h₂.restrictScalars ℝ)).const_mul 2
  have he : (fun y => fderiv ℝ f y v) =ᶠ[𝓝 0] (fun y => 2 * ⟪g y,fderiv ℂ g y v⟫) := by
    filter_upwards [hc.eventually (by decide)] with x hx
    exact first_norm (hx.differentiableAt (by decide)) _
  have H := DFunLike.congr_fun (h₁.unique (h₃.congr_of_eventuallyEq he)) v
  simp [fderivInnerCLM_apply] at H
  exact H

theorem levi_norm (hc : ContDiffAt ℂ 2 g 0) (hi : Function.Injective (fderiv ℂ g 0))
    (v : M) (hv : v ≠ 0) :
    0 < Hess (fun y => ‖g y‖ ^ 2) 0 v v +
      Hess (fun y => ‖g y‖ ^ 2) 0 (Complex.I • v) (Complex.I • v) := by
  have hn : 0 < ‖fderiv ℂ g 0 v‖ :=
    norm_pos_iff.mpr (fun h => hv (hi (h.trans (map_zero _).symm)))
  rw [second_norm hc,second_norm hc]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_smul,Complex.I_mul_I,
    neg_smul,one_smul,inner_neg_right,norm_smul,Complex.norm_I,one_mul]
  linarith [sq_pos_of_pos hn]

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
