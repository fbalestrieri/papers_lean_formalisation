import ConjectureE.GeometricCohomology.Restriction.RectWeight

/-! # The scalar in the rectangular formula is nonzero -/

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

theorem signed_positive {f : ℝ → ℂ} (h : Continuous f) {c d : ℝ}
    (l : ℂ →L[ℝ] ℝ)
    (hs : (c < d ∧ ∀ t, 0 < l (f t)) ∨ (d < c ∧ ∀ t, l (f t) < 0)) :
    0 < l (∫ t in c..d, f t) := by
  rw [← l.intervalIntegral_comp_comm (h.intervalIntegrable _ _)]
  rcases hs with ⟨hl,hp⟩ | ⟨hl,hp⟩
  · exact intervalIntegral.integral_pos hl (l.continuous.comp h).continuousOn
      (fun t _ => (hp t).le) ⟨_,Set.left_mem_Icc.mpr hl.le,hp _⟩
  rw [intervalIntegral.integral_symm,← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_pos hl (l.continuous.comp h).neg.continuousOn
    (fun t _ => (neg_pos.mpr (hp t)).le) ⟨_,Set.left_mem_Icc.mpr hl.le,neg_pos.mpr (hp _)⟩

theorem horizontal_sign (hz : z ∈ avoids a b)
    (h : (a.re < b.re ∧ a.im < z.im) ∨ (b.re < a.re ∧ z.im < a.im)) :
    0 < (∫ t : ℝ in a.re..b.re, kernel z (t + a.im * I)).im := by
  have hc : Continuous (fun t : ℝ => kernel z (t + a.im * I)) :=
    (show Continuous (fun t : ℝ => (t : ℂ) + a.im * I - z) by fun_prop).inv₀
      (fun t => sub_ne_zero.mpr (horizontal_ne hz t))
  have hm (t : ℝ) := normSq_pos.mpr (sub_ne_zero.mpr (horizontal_ne hz t))
  apply signed_positive hc imCLM
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · refine Or.inl ⟨h₁,fun t => ?_⟩
    change 0 < (kernel z _).im
    rw [kernel,inv_im]
    exact div_pos (by simp [h₂]) (hm t)
  refine Or.inr ⟨h₁,fun t => ?_⟩
  change (kernel z _).im < 0
  rw [kernel,inv_im]
  exact div_neg_of_neg_of_pos (by simp [h₂]) (hm t)

theorem vertical_sign (hz : z ∈ avoids a b)
    (h : (a.im < b.im ∧ z.re < b.re) ∨ (b.im < a.im ∧ b.re < z.re)) :
    0 < (∫ t : ℝ in a.im..b.im, kernel z (b.re + t * I)).re := by
  have hc : Continuous (fun t : ℝ => kernel z (b.re + t * I)) :=
    (show Continuous (fun t : ℝ => (b.re : ℂ) + t * I - z) by fun_prop).inv₀
      (fun t => sub_ne_zero.mpr (vertical_ne hz t))
  have hm (t : ℝ) := normSq_pos.mpr (sub_ne_zero.mpr (vertical_ne hz t))
  apply signed_positive hc reCLM
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · refine Or.inl ⟨h₁,fun t => ?_⟩
    change 0 < (kernel z _).re
    rw [kernel,inv_re]
    exact div_pos (by simp [h₂]) (hm t)
  refine Or.inr ⟨h₁,fun t => ?_⟩
  change (kernel z _).re < 0
  rw [kernel,inv_re]
  exact div_neg_of_neg_of_pos (by simp [h₂]) (hm t)

theorem weight_ne (hz : z ∈ inside a b) : weight a b z ≠ 0 := by
  have hr := hz.1.trans hz.2.1
  have hi := hz.2.2.1.trans hz.2.2.2
  obtain ⟨h₁,h₂⟩ := avoids_both hz
  have h : 0 < (weight a b z).im := by
    simp only [weight,wedgeIntegral,smul_eq_mul,add_im,I_mul_im]
    exact add_pos (add_pos (horizontal_sign h₁ (.inl ⟨hr,hz.2.2.1⟩))
      (vertical_sign h₁ (.inl ⟨hi,hz.2.1⟩)))
      (add_pos (horizontal_sign h₂ (.inr ⟨hr,hz.2.2.2⟩)) (vertical_sign h₂ (.inr ⟨hi,hz.1⟩)))
  exact fun e => h.ne' (by rw [e,zero_im])

end Rect

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
