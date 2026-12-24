import ConjectureE.GeometricCohomology.DeRham.Algebra

/-! # Naturality of exterior products -/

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

theorem pull_sum {ι : Type} [Fintype ι] (u : ι → Alt E n) (L : F →L[ℝ] E) :
    (∑ i, u i).compContinuousLinearMap L = ∑ i, (u i).compContinuousLinearMap L := by
  ext v
  rw [compContinuousLinearMap_apply,sum_apply,sum_apply]
  rfl

theorem pull_insert (α : E →L[ℝ] ℝ) (u : Alt E n) (L : F →L[ℝ] E) :
    (insert α u).compContinuousLinearMap L = insert (α.comp L) (u.compContinuousLinearMap L) := by
  ext v
  rw [compContinuousLinearMap_apply,insert_apply,insert_apply]
  rfl

theorem pull_scalar (u : Alt E 0) (L : F →L[ℝ] E) :
    (scalar F).symm (u.compContinuousLinearMap L) = (scalar E).symm u := by
  change u (⇑L ∘ (0 : Fin 0 → F)) = u (0 : Fin 0 → E)
  exact congrArg u (Subsingleton.elim _ _)

theorem pull_wedge [FiniteDimensional ℝ E] (u : Alt E n) (v : Alt E m) (L : F →L[ℝ] E)
    (h : n + m = k := by omega) :
    (wedgeAt k u v h).compContinuousLinearMap L =
      wedgeAt k (u.compContinuousLinearMap L) (v.compContinuousLinearMap L) h := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = m := by omega
    rw [wedge_scalar_left,wedge_scalar_left,pull_scalar]
    rfl
  | succ n ih =>
    obtain ⟨α,a,rfl⟩ := decompose u
    obtain rfl : k = n+m+1 := by omega
    rw [wedge_sum_left,pull_sum,pull_sum,wedge_sum_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [insert_wedge_left _ _ _ (k := n+m),pull_insert,ih (a i) (k := n+m) rfl,pull_insert,
      insert_wedge_left _ _ _ (k := n+m)]

theorem smooth_bilinear {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u : F → E} {v : F → G} {t : F} (B : E →L[ℝ] G →L[ℝ] H)
    (hu : ContDiffAt ℝ ∞ u t) (hv : ContDiffAt ℝ ∞ v t) :
    ContDiffAt ℝ ∞ (fun z => B (u z) (v z)) t :=
  (B.contDiff.contDiffAt.comp t hu).clm_apply hv

theorem smooth_wedge {u : F → Alt E n} {v : F → Alt E m} {t : F}
    (hu : ContDiffAt ℝ ∞ u t) (hv : ContDiffAt ℝ ∞ v t) (h : n + m = k := by omega) :
    ContDiffAt ℝ ∞ (fun z => wedgeAt k (u z) (v z) h) t :=
  smooth_bilinear (H := Alt E k) (wedgeMap E n m k h) hu hv

end Alt
end DeRham

end
end ConjectureE.GeometricCohomology
