import ConjectureE.GeometricCohomology.DeRham.Algebra

/-! # The exterior derivative of an exterior product -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X Y Z : TopCat.{0}} {n m : ℕ}

variable {a : Atlas E X} {U V W : Opens X} {x y : X} {z : E}

namespace Alt

open ContinuousAlternatingMap
variable {u v : Alt E n} {α β : E →L[ℝ] ℝ} {k : ℕ}

theorem bilinear_derivative {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u : F → E} {v : F → G} {t : F} (B : E →L[ℝ] G →L[ℝ] H)
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    fderiv ℝ (fun z => B (u z) (v z)) t =
      (B.flip (v t)).comp (fderiv ℝ u t) + (B (u t)).comp (fderiv ℝ v t) := by
  rw [add_comm]
  exact ((B.hasFDerivAt.comp t hu.hasFDerivAt).clm_apply hv.hasFDerivAt).fderiv

theorem comp_sum {ι : Type} [Fintype ι] (A : ι → E →L[ℝ] F) (L : F →L[ℝ] G) :
    L.comp (∑ i, A i) = ∑ i, L.comp (A i) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,
    _root_.map_sum,ContinuousLinearMap.sum_apply]
  rfl

theorem comp_rank_one (α : E →L[ℝ] ℝ) (u : F) (L : F →L[ℝ] G) :
    L.comp (α.smulRight u) = α.smulRight (L u) := by
  apply ContinuousLinearMap.ext
  intro x
  exact map_smul L (α x) u

variable [FiniteDimensional ℝ E]

theorem raise_left (L : E →L[ℝ] Alt E n) (v : Alt E m) (h : n + m = k := by omega) :
    raise E k (((wedgeMap E n m k h).flip v).comp L) =
      wedgeAt (k+1) (raise E n L) v := by
  obtain ⟨α,u,rfl⟩ := rank_one L
  rw [comp_sum,_root_.map_sum,_root_.map_sum,wedge_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_rank_one]
  exact (insert_wedge_left (α i) (u i) v h).symm

theorem raise_right (u : Alt E n) (L : E →L[ℝ] Alt E m) (h : n + m = k := by omega) :
    raise E k ((wedgeMap E n m k h u).comp L) =
      (-1:ℝ)^n • wedgeAt (k+1) u (raise E m L) := by
  obtain ⟨α,v,rfl⟩ := rank_one L
  rw [comp_sum,_root_.map_sum,_root_.map_sum,wedge_sum_right,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_rank_one]
  change insert (α i) (wedgeAt k u (v i) h) = (-1:ℝ)^n • wedgeAt (k+1) u (insert (α i) (v i))
  rw [insert_wedge_right _ _ _ h,smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]

theorem ext_wedge {u : E → Alt E n} {v : E → Alt E m}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (h : n + m = k := by omega) :
    extDeriv (fun t => wedgeAt k (u t) (v t) h) z =
      wedgeAt (k+1) (extDeriv u z) (v z) + (-1:ℝ)^n • wedgeAt (k+1) (u z) (extDeriv v z) := by
  change raise E k (fderiv ℝ (fun t => wedgeAt k (u t) (v t) h) z) = _
  rw [bilinear_derivative (H := Alt E k) (wedgeMap E n m k h) hu hv,map_add,
    raise_left,raise_right]
  rfl

end Alt
end DeRham

end
end ConjectureE.GeometricCohomology
