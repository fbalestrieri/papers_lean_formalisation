import ConjectureE.ComparisonTheory.CurveBundle
import Mathlib.Topology.MetricSpace.Contracting

/-! # A continuous family of homeomorphisms from small perturbations -/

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

/-- Small Lipschitz perturbations in the second coordinate are
invertible, with an inverse depending continuously on the parameter. -/
theorem perturb (d : T × ℂ → ℂ) (hc : Continuous d)
    (hd : ∀ t z w, dist (d (t,z)) (d (t,w)) ≤ (1/2 : ℝ) * dist z w) :
    ∃ e : T × ℂ ≃ₜ T × ℂ, ∀ z, e z = (z.1,z.2 + d z) := by
  let K : ℝ≥0 := 1/2
  let f (z : T × ℂ) (w : ℂ) := z.2 - d (z.1,w)
  have he (z) : ContractingWith K (f z) := by
    refine ⟨by unfold K; norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    unfold f
    rw [dist_sub_left]
    simpa [K] using hd z.1 x y
  let a z := ContractingWith.fixedPoint (f z) (he z)
  have hf (z) : f z (a z) = a z := (he z).fixedPoint_isFixedPt
  have ha : Continuous a := by
    refine continuous_iff_continuousAt.mpr fun z => tendsto_iff_dist_tendsto_zero.mpr ?_
    let u (t : T × ℂ) := dist (a z) (f t (a z)) / (1 - (K : ℝ))
    have hu : Continuous u := by unfold u f; fun_prop
    have hz : u z = 0 := by unfold u; rw [hf,dist_self,zero_div]
    refine squeeze_zero (fun t => dist_nonneg) (g := u) ?_ (hz ▸ hu.continuousAt)
    intro t
    rw [dist_comm]
    exact (he t).dist_fixedPoint_le _
  refine ⟨{ toFun := fun z => (z.1,z.2 + d z)
            invFun := fun z => (z.1,a z)
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := continuous_fst.prodMk (continuous_snd.add hc)
            continuous_invFun := continuous_fst.prodMk ha },fun _ => rfl⟩
  · intro z
    exact Prod.ext rfl (Eq.symm ((he (z.1,z.2 + d z)).fixedPoint_unique
      (x := z.2) (add_sub_cancel_right _ _)))
  · intro z
    exact Prod.ext rfl (sub_eq_iff_eq_add.mp (hf z)).symm

end Punctures
end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
