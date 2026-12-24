import ConjectureE.GeometricCohomology.Restriction.RectCauchy

/-! # The scalar in the rectangular formula is constant -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Cartan
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter Metric Complex
variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s t u : Set M} {x : M} {n m : ℕ}

namespace Rect
variable {a b z : ℂ}

theorem kernel_path_deriv {U : Set ℂ} (p : ℝ → ℂ) (hp : Continuous p)
    (hu : IsOpen U) (hz : z ∈ U) (h : ∀ w ∈ U, ∀ t, p t ≠ w)
    (c d : ℝ) :
    HasDerivAt (fun w => ∫ t : ℝ in c..d, kernel w (p t))
      (∫ t : ℝ in c..d, (kernel z (p t)) ^ 2) z := by
  have H (t : ℝ) (w : ℂ) (hw : w ∈ U) :
      HasDerivAt (fun x => kernel x (p t)) ((kernel w (p t)) ^ 2) w := by
    have hh := ((hasDerivAt_id' w).const_sub (p t)).inv (sub_ne_zero.mpr (h w hw t))
    simpa [kernel] using hh
  refine deriv_integral hu hz ?_ (fun t _ w hw => (H t w hw).differentiableAt.differentiableWithinAt)
    (fun t _ => H t z hz)
  exact ((hp.comp continuous_snd).sub continuous_fst).continuousOn.inv₀
    (fun x hx => sub_ne_zero.mpr (h x.1 hx.1 x.2))

theorem kernel_horizontal (hz : z ∈ avoids a b) :
    (∫ t : ℝ in a.re..b.re, (kernel z (t + a.im * I)) ^ 2) =
      kernel z a - kernel z (b.re + a.im * I) := by
  let f (t : ℝ) := -kernel z (t + a.im * I)
  have hc : Continuous (fun t : ℝ => kernel z (t + a.im * I)) :=
    (show Continuous (fun t : ℝ => (t : ℂ) + a.im * I - z) by fun_prop).inv₀
      (fun t => sub_ne_zero.mpr (horizontal_ne hz t))
  have hd (t : ℝ) : HasDerivAt f ((kernel z (t + a.im * I)) ^ 2) t := by
    have hh := ((((hasDerivAt_id' (t : ℂ)).add_const (a.im * I)).sub_const z).inv
      (sub_ne_zero.mpr (horizontal_ne hz t))).neg.comp_ofReal
    simpa [f,kernel,div_eq_mul_inv] using hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((hc.pow 2).intervalIntegrable _ _)]
  simp [f]
  ring

theorem kernel_vertical (hz : z ∈ avoids a b) :
    I * (∫ t : ℝ in a.im..b.im, (kernel z (b.re + t * I)) ^ 2) =
      kernel z (b.re + a.im * I) - kernel z b := by
  let f (t : ℝ) := -kernel z (b.re + t * I)
  have hc : Continuous (fun t : ℝ => kernel z (b.re + t * I)) :=
    (show Continuous (fun t : ℝ => (b.re : ℂ) + t * I - z) by fun_prop).inv₀
      (fun t => sub_ne_zero.mpr (vertical_ne hz t))
  have hd (t : ℝ) : HasDerivAt f (I * (kernel z (b.re + t * I)) ^ 2) t := by
    have hh := (((((hasDerivAt_id' (t : ℂ)).mul_const I).const_add (b.re : ℂ)).sub_const z).inv
      (sub_ne_zero.mpr (vertical_ne hz t))).neg.comp_ofReal
    simpa [f,kernel,div_eq_mul_inv] using hh
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (((hc.pow 2).const_mul I).intervalIntegrable _ _)]
  simp [f]
  ring

theorem kernel_wedge_deriv (hz : z ∈ avoids a b) :
    HasDerivAt (fun w => wedgeIntegral a b (kernel w)) (kernel z a - kernel z b) z := by
  have hh := kernel_path_deriv _ (by fun_prop) (avoids_open _ _) hz
    (fun _ h => horizontal_ne h) a.re b.re
  have hv := kernel_path_deriv _ (by fun_prop) (avoids_open _ _) hz
    (fun _ h => vertical_ne h) a.im b.im
  have H := hh.add (hv.const_mul I)
  rw [kernel_horizontal hz,kernel_vertical hz,sub_add_sub_cancel] at H
  exact H

theorem weight_deriv (hz : z ∈ inside a b) : HasDerivAt (weight a b) 0 z := by
  have h := (kernel_wedge_deriv (avoids_both hz).1).add
    (kernel_wedge_deriv (avoids_both hz).2)
  rw [sub_add_sub_cancel,sub_self] at h
  exact h

theorem inside_convex (a b : ℂ) : Convex ℝ (inside a b) := by
  intro x hx y hy u v hu hv he
  have h₁ := (convex_Ioo a.re b.re) (x := x.re) (y := y.re) ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩ hu hv he
  have h₂ := (convex_Ioo a.im b.im) (x := x.im) (y := y.im) hx.2.2 hy.2.2 hu hv he
  unfold inside
  simp only [Set.mem_setOf,add_re,add_im,smul_re,smul_im]
  exact ⟨h₁.1,h₁.2,h₂⟩

theorem weight_constant {w : ℂ} (hz : z ∈ inside a b) (hw : w ∈ inside a b) :
    weight a b z = weight a b w :=
  (inside_open a b).is_const_of_deriv_eq_zero (inside_convex a b).isPreconnected
    (fun _ h => (weight_deriv h).differentiableAt.differentiableWithinAt)
    (fun _ h => (weight_deriv h).deriv) hz hw

end Rect

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
