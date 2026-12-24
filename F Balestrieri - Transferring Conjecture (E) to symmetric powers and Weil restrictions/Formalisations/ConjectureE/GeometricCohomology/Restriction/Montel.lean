import ConjectureE.GeometricCohomology.Restriction.CousinDomain
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! # Montel compactness in analytic charts -/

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

variable {A : Arcs M} {b : ℝ}

theorem equi_holomorphic (h : Modelled A n) (hs : s ∈ 𝓝 x) (b : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ f : M → ℂ, Hol A f s → (∀ z ∈ s, ‖f z‖ ≤ b) → dist (f x) (f y) < ε := by
  obtain ⟨e,he,hx⟩ := h x
  let a := e.symm x
  have ha : a ∈ e.source := e.map_target hx
  have hax : e a = x := e.right_inv hx
  obtain ⟨r,hr,i⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds ha)
      ((e.continuousAt ha).preimage_mem_nhds (show s ∈ 𝓝 (e a) from hax ▸ hs)))
  obtain ⟨R,hR'⟩ := exists_gt (max 1 (2*b/ε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hR'
  have hR : 0 < R := zero_lt_one.trans h₁
  filter_upwards [e.open_target.mem_nhds hx,(e.symm.continuousAt hx).preimage_mem_nhds
    (ball_mem_nhds a (div_pos hr hR))] with y hy hy' f hf hb'
  let u (z : ℂ) := a + z • (e.symm y - a)
  have h₀ : u 0 = a := by simp [u]
  have h₃ : u 1 = e.symm y := by simp [u]
  have hu (z) (hz : z ∈ ball (0 : ℂ) R) : u z ∈ e.source ∧ e (u z) ∈ s := by
    apply i
    rw [mem_ball,dist_eq_norm]
    unfold u
    rw [add_sub_cancel_left,norm_smul]
    have hn : ‖e.symm y - a‖ < r/R := by
      rwa [← dist_eq_norm,← mem_ball]
    exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le
      (norm_nonneg _)).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hR).mp hn)
  have hd : DifferentiableOn ℂ (f ∘ e ∘ u) (ball (0 : ℂ) R) := by
    intro z hz
    have hu' : AnalyticAt ℂ u z := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have h' := (he.forward _ (hu _ hz).1).arc (c := u) (z := z) hu' rfl
    exact ((hf _ (hu _ hz).2).analytic h' rfl).differentiableAt.differentiableWithinAt
  have hm : Set.MapsTo (f ∘ e ∘ u) (ball 0 R) (closedBall ((f ∘ e ∘ u) 0) (2*b)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (hb' _ (hu _ hz).2) (hb' _ (hu _ (mem_ball_self hR)).2))
  have H := dist_le_div_mul_dist_of_mapsTo_ball hd hm
    (show (1 : ℂ) ∈ ball 0 R by simpa using h₁)
  simp only [Function.comp_apply,h₀,h₃,hax,e.right_inv hy,dist_zero_right,norm_one,mul_one] at H
  rw [dist_comm]
  exact H.trans_lt ((div_lt_iff₀ hR).mpr (by rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp h₂))

theorem montel [CompactSpace N] (h : Modelled A n) (hs : IsOpen s)
    (j : N → M) (hj : Continuous j) (hi : ∀ x, j x ∈ s)
    (S : Set C(N,ℂ)) (H : ∀ u ∈ S, ∃ f, Hol A f s ∧ (∀ z ∈ s, ‖f z‖ ≤ b) ∧ ∀ x, u x = f (j x)) :
    IsCompact (closure S) := by
  let e := (ContinuousMap.isometryEquivBoundedOfCompact N ℂ).toHomeomorph
  have he (u : C(N,ℂ)) (x : N) : e u x = u x := rfl
  suffices hh : IsCompact (closure (e '' S)) by
    rw [← e.image_closure] at hh
    exact e.isEmbedding.isCompact_iff.mpr hh
  apply BoundedContinuousFunction.arzela_ascoli (closedBall 0 b) (isCompact_closedBall _ _)
  · rintro _ x ⟨u,hu,rfl⟩
    obtain ⟨f,_,hb,hf⟩ := H u hu
    rw [mem_closedBall,dist_zero_right,he,hf]
    exact hb _ (hi x)
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  filter_upwards [hj.continuousAt.eventually (equi_holomorphic h
    (hs.mem_nhds (hi x)) b hε)] with y hy
  rintro ⟨_,u,hu,rfl⟩
  obtain ⟨f,hf,hb,he'⟩ := H u hu
  change dist (u x) (u y) < _
  rw [he',he']
  exact hy f hf hb

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
