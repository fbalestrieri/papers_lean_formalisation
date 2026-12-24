import ConjectureE.ComparisonTheory.CurveShift

/-! # Moving punctures over a parameter neighbourhood -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter Direct
open scoped NNReal

namespace Punctures

variable {T ι : Type} [TopologicalSpace T] [Fintype ι]

/-- Distinct complex numbers varying continuously can be brought
locally to a fixed configuration by a family of plane homeomorphisms. -/
theorem move_points {U : Set T} (hu : IsOpen U) {x : T} (hx : x ∈ U)
    (p : ι → T → ℂ) (hp : ∀ i, ContinuousOn (p i) U)
    (hi : Function.Injective (fun i => p i x)) :
    ∃ V : Set T, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ ∃ e : V × ℂ ≃ₜ V × ℂ,
      (∀ z, (e z).1 = z.1) ∧ ∀ t i, e (t,p i x) = (t,p i t.val) := by
  let c (i : ι) := p i x
  obtain ⟨r,hr,hs⟩ := radius c hi
  let v (t : T) (i : ι) := r⁻¹ • (p i t - c i)
  have hc : ContinuousAt (fun t => ∑ i, ‖v t i‖) x :=
    by
    apply ContinuousOn.continuousAt _ (hu.mem_nhds hx)
    apply continuousOn_iff_continuous_restrict.mpr
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_const.smul ((continuousOn_iff_continuous_restrict.mp (hp i)).sub
      continuous_const)).norm
  have hz : (∑ i, ‖v x i‖) < (1/2:ℝ) := by simp [v,c]
  let V := interior (U ∩ {t | (∑ i, ‖v t i‖) < (1/2:ℝ)})
  have hv : V ⊆ U := interior_subset.trans Set.inter_subset_left
  have hx' : x ∈ V := mem_interior_iff_mem_nhds.mpr
    (inter_mem (hu.mem_nhds hx) (hc (gt_mem_nhds hz)))
  let d (z : V × ℂ) := shift r c (v z.1.val) z.2
  have hd : Continuous d := by
    refine continuous_finsetSum _ fun i _ => ?_
    have h : Continuous (fun z : V × ℂ => p i z.1.val) :=
      (hp i).comp_continuous continuous_fst.subtype_val (fun _ => hv (Subtype.property _))
    exact (show Continuous (fun z : V × ℂ => tent r (c i) z.2) by
      unfold tent; fun_prop).smul (continuous_const.smul (h.sub continuous_const))
  obtain ⟨e,he⟩ := perturb d hd (fun t z w => (shift_dist r c (v t.val) z w).trans
    (mul_le_mul_of_nonneg_right (le_of_lt (interior_subset t.property).2) dist_nonneg))
  refine ⟨V,hv,isOpen_interior,hx',e,fun z => by rw [he],fun t i => ?_⟩
  rw [he]
  refine Prod.ext rfl ?_
  change c i + shift r c (v t.val) (c i) = p i t.val
  rw [shift_at hr c hs]
  unfold v
  rw [smul_inv_smul₀ hr.ne',add_sub_cancel]

end Punctures
end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
