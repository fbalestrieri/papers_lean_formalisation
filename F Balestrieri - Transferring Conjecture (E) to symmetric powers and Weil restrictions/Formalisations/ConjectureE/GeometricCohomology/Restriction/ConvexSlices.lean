import ConjectureE.GeometricCohomology.Restriction.UpperCharts

/-! # Uniform upper slices at a partially convex minimum -/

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
variable {P Q R : Set X}

open Metric Filter Topology
variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {f : Three × N → ℝ} {r : ℝ} {J : Set N} {t : ℝ}

def shell (r : ℝ) : Set Three := closedBall 0 (6*r) \ ball 0 r

theorem middle_point (hr : 0 < r) :
    ∃ z, z ∈ shell r ∧ z ∈ ball (0 : Three) (6*r) := by
  obtain ⟨z,hz⟩ := exists_norm_eq Three (show 0 ≤ 3*r by positivity)
  refine ⟨z,⟨?_,?_⟩,?_⟩
  · rw [mem_closedBall,dist_zero_right,hz]; linarith
  · rw [mem_ball,dist_zero_right,hz]; linarith
  rw [mem_ball,dist_zero_right,hz]; linarith

omit [NormedSpace ℝ N] in
theorem shell_bound (hr : 0 < r)
    (hc : ∀ v ∈ shell r, ContinuousAt f (v,0))
    (hm : ∀ v ∈ shell r, f 0 < f (v,0)) :
    ∃ s > f 0, ∃ U ∈ 𝓝 (0 : N), ∀ b ∈ U, ∀ v ∈ shell r, s < f (v,b) := by
  obtain ⟨z,hz,_⟩ := middle_point hr
  have hs : IsCompact (shell r) := (isCompact_closedBall _ _).diff isOpen_ball
  let g (x : Three) := (x,(0 : N))
  have hg : Continuous g := continuous_id.prodMk continuous_const
  have he : ContinuousOn (f ∘ g) (shell r) :=
    fun x hx => ((hc x hx).comp (f := g) hg.continuousAt).continuousWithinAt
  obtain ⟨v,hv,he⟩ := hs.exists_isMinOn ⟨z,hz⟩ he
  obtain ⟨s,h₁,h₂⟩ := exists_between (hm v hv)
  let W := {p | s < f p}
  have hw : shell r ×ˢ {(0 : N)} ⊆ interior W := by
    rintro ⟨x,b⟩ ⟨hx,hb⟩
    dsimp only at hx hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    have h' : s < f (x,0) := h₂.trans_le (he hx)
    apply mem_interior_iff_mem_nhds.mpr
    exact (hc x hx).preimage_mem_nhds (t := Set.Ioi s) (isOpen_Ioi.mem_nhds h')
  obtain ⟨_,U,_,hU,i,j,k⟩ := generalized_tube_lemma hs isCompact_singleton isOpen_interior hw
  refine ⟨s,h₁,U,hU.mem_nhds (j (Set.mem_singleton _)),fun b hb x hx => ?_⟩
  exact interior_subset (s := W) (a := (x,b)) (k ⟨i hx,hb⟩)

theorem convex_slices (hr : 0 < r) (hj : IsOpen J) [ContractibleSpace J]
    (hc : ContinuousOn f (ball 0 (6*r) ×ˢ J))
    (hv : ∀ b ∈ J, ConvexOn ℝ (ball 0 (6*r)) (fun v => f (v,b)))
    (hs : ∀ b ∈ J, ∀ v ∈ shell r, t < f (v,b)) (K : Type) [CommRing K] :
    GoodPair (Y := TopCat.of (Three × N)) ((ball 0 (6*r) ×ˢ J) ∩ {y | t < f y}) K := by
  let Ω := (ball (0 : Three) (6*r) ×ˢ J) ∩ {y | t < f y}
  have ho : IsOpen Ω := hc.isOpen_inter_preimage (isOpen_ball.prod hj) isOpen_Ioi
  obtain ⟨z,hz,hz'⟩ := middle_point hr
  refine Tube.good ho hj (z := z) (fun b hb => ⟨⟨hz',hb⟩,hs b hb z hz⟩)
    (fun _ h => h.1.2) ?_
  intro b hb
  let C := {v | v ∈ ball (0 : Three) (6*r) ∧ f (v,b) ≤ t}
  have hC : ∀ v ∈ C, ‖v‖ ≤ r := by
    intro v h
    by_contra! e
    have he : v ∉ ball (0 : Three) r := by rw [mem_ball,dist_zero_right]; exact e.not_gt
    exact h.2.not_gt (hs b hb v ⟨ball_subset_closedBall h.1,he⟩)
  have he : Tube.slice Ω b = ConvexExterior.exterior r C := by
    ext x
    change (x ∈ ball (0 : Three) (6*r) ∧ b ∈ J) ∧ t < f (x,b) ↔
      x ∈ ball (0 : Three) (6*r) ∧ ¬(x ∈ ball (0 : Three) (6*r) ∧ f (x,b) ≤ t)
    exact ⟨fun h => ⟨h.1.1,fun e => h.2.not_ge e.2⟩,fun h => ⟨⟨h.1,hb⟩,
      lt_of_not_ge (fun e => h.2 ⟨h.1,e⟩)⟩⟩
  rw [he]
  exact ConvexExterior.good hr hC ((hv b hb).convex_le t) K

theorem SmallUpper.critical {R : ℝ} (hR : 0 < R)
    (hc : ∀ᶠ p in 𝓝 (0 : Three × N), ContinuousAt f p)
    (hv : ∀ᶠ b in 𝓝 (0 : N), ConvexOn ℝ (ball 0 R) (fun v => f (v,b)))
    (hm : ∀ v ∈ ball (0 : Three) R, v ≠ 0 → f 0 < f (v,0))
    (K : Type) [CommRing K] : SmallUpper f K := by
  intro U hU
  obtain ⟨d,hd,i⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hc)
  let r := min R d / 7
  have hr : 0 < r := by unfold r; positivity
  have he : 6*r < min R d := by
    have H := lt_min hR hd
    unfold r
    linarith
  have h₁ := he.trans_le (min_le_left _ _)
  have h₂ := he.trans_le (min_le_right _ _)
  have hi {v : Three} (hv : v ∈ closedBall 0 (6*r)) {b : N} (hb : b ∈ ball 0 d) :
      (v,b) ∈ U ∧ ContinuousAt f (v,b) := by
    apply i
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    rw [mem_closedBall,dist_zero_right] at hv
    rw [mem_ball,dist_zero_right] at hb
    exact max_lt (hv.trans_lt h₂) hb
  obtain ⟨s,hs,W,hw,h⟩ := shell_bound (f := f) hr
    (fun v hv => (hi hv.1 (mem_ball_self hd)).2) (fun v hv =>
      hm v (closedBall_subset_ball h₁ hv.1) (fun e => hv.2 (e.symm ▸ mem_ball_self hr)))
  obtain ⟨a,ha,j⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hw (inter_mem hv (ball_mem_nhds (0 : N) hd)))
  let V := ball (0 : Three) (6*r) ×ˢ ball (0 : N) a
  have hm : (0 : Three × N) ∈ V := ⟨mem_ball_self (by positivity),mem_ball_self ha⟩
  have H (p : Three × N) (hp : p ∈ V) := hi (ball_subset_closedBall hp.1) (j hp.2).2.2
  haveI := (convex_ball (0 : N) a).contractibleSpace ⟨0,mem_ball_self ha⟩
  refine ⟨V,isOpen_ball.prod isOpen_ball,hm,fun p hp => (H p hp).1,
    ((convex_ball _ _).prod (convex_ball _ _)).contractibleSpace ⟨_,hm⟩,s,hs,?_⟩
  intro t _ ht
  exact convex_slices hr isOpen_ball (fun p hp => (H p hp).2.continuousWithinAt)
    (fun b hb => (show ConvexOn ℝ (ball 0 R) (fun v => f (v,b)) from (j hb).2.1).subset
      (ball_subset_ball h₁.le) (convex_ball _ _))
    (fun b hb v hv => ht.trans (h b (j hb).1 v hv)) K

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
