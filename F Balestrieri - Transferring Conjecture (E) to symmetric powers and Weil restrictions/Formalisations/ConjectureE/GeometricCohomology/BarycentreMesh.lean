import ConjectureE.GeometricCohomology.AffineSimplex

/-! # The barycentre contracts the mesh in the standard simplex -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Subdivision

open CategoryTheory AlgebraicTopology
open scoped Simplicial

variable {A B K : Type} [AddCommGroup K] {n : ℕ}

variable {b : Centre A} {c : Centre B}

open Metric Filter
open scoped Topology
variable {r : ℝ} {m k : ℕ}

theorem affine_ball {a : Simplex m} {v : Tuple (Simplex m) n}
    (hv : ∀ i, v i ∈ closedBall a r) (t : Simplex n) : affine v t ∈ closedBall a r := by
  change (affine v t).val ∈ closedBall a.val r
  exact (convex_closedBall a.val r).sum_mem
    (fun i _ => t.2.1 i) t.2.2 (fun i _ => hv i)

theorem mean_dist (v : Tuple (Simplex m) n) (_hr : 0 ≤ r) (hv : Diameter v r)
    (i : Fin (n+1)) : dist (v i) (mean m n v) ≤ ratio n * r := by
  let w : Simplex n := stdSimplex.barycenter
  have he : (v i).val - (mean m n v).val =
      ∑ j, w.val j • ((v i).val - (v j).val) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,w.property.2,one_smul]
    rfl
  change dist (v i).val (mean m n v).val ≤ _
  rw [dist_eq_norm,he]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),sub_self,smul_zero,norm_zero,add_zero]
  refine (Finset.sum_le_card_nsmul _ _ (((n : ℝ) + 1)⁻¹ * r) ?_).trans ?_
  swap
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
      Nat.add_sub_cancel,nsmul_eq_mul,ratio,div_eq_mul_inv,mul_assoc]
  · intro j _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.2.1 j)]
    have hw : w.val j = ((n : ℝ) + 1)⁻¹ := by simp [w]
    rw [hw]
    exact mul_le_mul_of_nonneg_left
      (show ‖(v i).val - (v j).val‖ ≤ r by rw [← dist_eq_norm]; exact hv _ _) (by positivity)

theorem mean_contracts (m : ℕ) : Contracts (mean m) where
  ball _ _ _ _ h := affine_ball h _
  centre _ _ _ := mean_dist _

theorem affine_diameter {v : Tuple (Simplex m) n} (hv : Diameter v r)
    (s t : Simplex n) : dist (affine v s) (affine v t) ≤ r := by
  apply mem_closedBall.mp
  apply affine_ball
  intro i
  rw [mem_closedBall,dist_comm]
  exact mem_closedBall.mp (affine_ball (a := v i) (v := v) (fun j => hv j i) t)

theorem vertices_diameter (n : ℕ) : Diameter (vertices n) 2 := by
  intro i j
  change dist (Pi.single i 1 : Fin (n+1) → ℝ) (Pi.single j 1 : Fin (n+1) → ℝ) ≤ _
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by norm_num [Pi.norm_single])

end Node.Subdivision

end
end ConjectureE.GeometricCohomology
