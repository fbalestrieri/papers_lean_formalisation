import ConjectureE.GeometricCohomology.Restriction.SupportingPlane
import ConjectureE.GeometricCohomology.Restriction.ConvexSlices

/-! # Hessian test for the upper-level criterion -/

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
variable {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] {f : M → ℝ}
    (e : (Three × N) ≃L[ℝ] M)

theorem hessian_uniform (d : Three →L[ℝ] M) (hc : ContDiffAt ℝ 2 f 0)
    (hp : ∀ v, v ≠ 0 → 0 < Hess f 0 (d v) (d v)) :
    ∀ᶠ x in 𝓝 (0 : M), ∀ v, v ≠ 0 → 0 < Hess f x (d v) (d v) := by
  let g (p : M × Three) := Hess f p.1 (d p.2) (d p.2)
  let W := {p | 0 < g p}
  have hw : {(0 : M)} ×ˢ sphere (0 : Three) 1 ⊆ interior W := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    dsimp only at hx hv
    obtain rfl := Set.mem_singleton_iff.mp hx
    have hg : ContinuousAt g (0,v) := by
      have hh : ContinuousAt (Hess f) 0 :=
        ((hc.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)).continuousAt
      have h := d.continuous.comp (continuous_snd (X := M))
      exact ((hh.comp (x := (0,v)) continuousAt_fst).clm_apply h.continuousAt).clm_apply h.continuousAt
    have h : 0 < g (0,v) := hp v (fun h => by simp [h] at hv)
    exact mem_interior_iff_mem_nhds.mpr
      (hg.preimage_mem_nhds (t := Set.Ioi 0) (isOpen_Ioi.mem_nhds h))
  obtain ⟨U,_,hU,_,i,j,k⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior hw
  filter_upwards [hU.mem_nhds (i (Set.mem_singleton _))] with x hx v hv
  have hn := norm_pos_iff.mpr hv
  have he : ‖v‖⁻¹ • v ∈ sphere (0 : Three) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ hn.ne']
  have h : 0 < Hess f x (d (‖v‖⁻¹ • v)) (d (‖v‖⁻¹ • v)) :=
    interior_subset (s := W) (a := (x,‖v‖⁻¹ • v)) (k ⟨hx,j he⟩)
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (by positivity)) (by positivity)

theorem SmallUpper.hessian (hc : ContDiffAt ℝ 2 f 0)
    (hz : fderiv ℝ f 0 = 0)
    (hp : ∀ v, v ≠ 0 → 0 < Hess f 0 (e (v,0)) (e (v,0)))
    (K : Type) [CommRing K] : SmallUpper (f ∘ e) K := by
  let d := e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Three N)
  have he : Tendsto e (𝓝 0) (𝓝 0) := (map_zero e) ▸ e.continuous.continuousAt (x := 0)
  have hd := (hc.eventually (by decide)).and (hessian_uniform d hc hp)
  obtain ⟨r,hr,i⟩ := Metric.mem_nhds_iff.mp (he hd)
  have h {x : Three} (hx : x ∈ ball 0 r) {b : N} (hb : b ∈ ball 0 r) :=
    i (show (x,b) ∈ ball 0 r by
      rw [mem_ball,dist_zero_right,Prod.norm_def]
      rw [mem_ball,dist_zero_right] at hx hb
      exact max_lt hx hb)
  refine SmallUpper.critical hr ?_ ?_ ?_ K
  · filter_upwards [ball_mem_nhds (0 : Three × N) hr] with p hp
    exact (show ContDiffAt ℝ 2 f (e p) from (i hp).1).continuousAt.comp e.continuous.continuousAt
  · filter_upwards [ball_mem_nhds (0 : N) hr] with b hb
    refine convex_of_support (convex_ball _ _) (fun x hx =>
      ⟨(fderiv ℝ f (e (x,b))).comp d,fun y hy => ?_⟩)
    have h₁ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
      h ((convex_ball _ _).add_smul_sub_mem hx hy ht) hb
    have eq (t : ℝ) : e (x,b) + t • d (y-x) = e (x + t • (y-x),b) := by
      change e (x,b) + t • e (y-x,0) = _
      rw [← map_smul,← map_add]
      simp
    have ha : f (e (x,b)) + fderiv ℝ f (e (x,b)) (d (y-x)) ≤
        f (e (x,b) + d (y-x)) := by
      refine affine_support (fun t ht => ?_) (fun hn t ht => ?_)
      · rw [eq]; exact (h₁ t ht).1
      rw [eq]; exact (h₁ t ht).2 _ (fun h => hn (h ▸ map_zero d))
    have heq : e (x,b) + d (y-x) = e (y,b) := by simpa using eq 1
    rw [heq] at ha
    exact ha
  intro v hv hn
  have h₁ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • v ∈ ball 0 r := by
    simpa using (convex_ball _ _).add_smul_sub_mem (mem_ball_self hr) hv ht
  have h₂ : f 0 + fderiv ℝ f 0 (e (v,0)) < f (0 + e (v,0)) := by
    refine strict_support (fun t ht => ?_) (fun t ht => ?_)
    · rw [zero_add,← map_smul,Prod.smul_mk,smul_zero]
      exact (h (h₁ t ht) (mem_ball_self hr)).1
    rw [zero_add,← map_smul,Prod.smul_mk,smul_zero]
    exact (h (h₁ t ht) (mem_ball_self hr)).2 v hn
  simpa [hz] using h₂

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
