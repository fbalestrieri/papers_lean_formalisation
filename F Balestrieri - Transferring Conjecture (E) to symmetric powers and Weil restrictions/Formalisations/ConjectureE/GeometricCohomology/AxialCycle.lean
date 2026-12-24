import ConjectureE.GeometricCohomology.SphereCover

/-! # The detector on the complement of the last coordinate axis -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Excision

open CategoryTheory AlgebraicTopology

open scoped Simplicial
open Cohomology Subdivision

namespace Sphere
variable {K : Type} [CommRing K]

theorem covered_connected {W : Set E} {i : Fin 3} (ho : IsOpen W) (hw : W.Nonempty)
    [ContractibleSpace (half W i 1)] [ContractibleSpace (half W i (-1))] :
    PathConnectedSpace (wider W i) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  rw [show wider W i = half W i 1 ∪ half W i (-1) from
    Set.ext (half_cover ho i).union]
  obtain ⟨x,hx⟩ := hw
  exact (isPathConnected_iff_pathConnectedSpace.mpr inferInstance).union
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance) ⟨x,.inl hx,.inl hx⟩

theorem axial_contractible {e : ℝ} (he : e ≠ 0) : ContractibleSpace (half first 1 e) := by
  apply half_contractible he
  intro v hv a b hb
  change v 0 ≠ 0 at hv
  change a * axis 1 e 0 + b * v 0 ≠ 0
  simpa [axis,PiLp.single_apply] using mul_ne_zero hb.ne' hv

theorem punctured_contractible {e : ℝ} (he : e ≠ 0) : ContractibleSpace (half axial 2 e) := by
  apply half_contractible he
  intro v hv a b hb
  change v 0 ≠ 0 ∨ v 1 ≠ 0 at hv
  change a * axis 2 e 0 + b * v 0 ≠ 0 ∨ a * axis 2 e 1 + b * v 1 ≠ 0
  simpa [axis,PiLp.single_apply] using
    hv.imp (mul_ne_zero hb.ne') (mul_ne_zero hb.ne')

def positive : first := ⟨axis 0 1,by change axis 0 1 0 ≠ 0; rw [axis_same]; norm_num⟩

def negative : first := ⟨axis 0 (-1),by change axis 0 (-1) 0 ≠ 0; rw [axis_same]; norm_num⟩

theorem components (b : first) : Joined b positive ∨ Joined b negative := by
  have hc : IsLinearMap ℝ (fun x : E => x 0) := (EuclideanSpace.proj 0).isLinear
  rcases lt_or_gt_of_ne b.property with h|h
  · right
    have hu := (convex_halfSpace_lt hc 0).isPathConnected ⟨b,h⟩
    have h' : (negative : E) 0 < 0 := by simp [negative,axis_same]
    exact (joinedIn_iff_joined b.property negative.property).mp
      ((hu.joinedIn _ h _ h').mono (fun _ hx => (show _ < _ from hx).ne))
  · left
    have hu := (convex_halfSpace_gt hc 0).isPathConnected ⟨b,h⟩
    have h' : 0 < (positive : E) 0 := by simp [positive,axis_same]
    exact (joinedIn_iff_joined b.property positive.property).mp
      ((hu.joinedIn _ h _ h').mono (fun _ hx => (show _ < _ from hx).ne'))

theorem axial_connected : PathConnectedSpace axial := by
  haveI := axial_contractible (one_ne_zero : (1 : ℝ) ≠ 0)
  haveI := axial_contractible (by norm_num : (-1 : ℝ) ≠ 0)
  exact covered_connected first_open ⟨_,positive.property⟩

end Sphere

end Node.Excision

end
end ConjectureE.GeometricCohomology
