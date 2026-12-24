import ConjectureE.GeometricCohomology.SingularPuritySmooth

/-! # Finite coefficients in singular purity via the relative complex -/

namespace ConjectureE.ComparisonTheory.Trace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

open ConjectureE.GeometricCohomology CategoryTheory TopologicalSpace
namespace Betti
open Node Node.Cohomology Node.Excision Node.Subdivision Node.Purity

variable {X Y : TopCat.{0}} {R : Type} [CommRing R] {n a b ℓ c : ℕ}

theorem smooth_three [MetrizableSpace X] {U : Opens X} (h : SmoothSupport U 4)
    (K : Type) [Field K] : Function.Injective (restrict (includeOpen U) K 3) := by
  let i : U ≤ ⊤ := le_top
  have hp := (h.local_three K).pair ⊤
  have he : Function.Injective (rho i K 3) := by
    have H (V : Opens X) (j : V ≤ ⊤) (e : ⊤ ⊓ U = V) : Function.Injective (rho j K 3) := by
      subst V
      exact hp.1 _ le_rfl
    exact H U i (top_inf_eq _)
  have hc : restrict (includeOpen U) K 3 =
      (rho i K 3).comp (restrict (includeOpen (⊤ : Opens X)) K 3) := by
    apply LinearMap.ext
    intro z
    exact restrict_comp (incl i) (includeOpen (⊤ : Opens X)) z
  rw [hc]
  exact he.comp (Lefschetz.Support.restrict_bijective (includeOpen ⊤) (Purity.all X)
    (TopCat.Homotopy.refl _) (TopCat.Homotopy.refl _) K 3).injective

end Betti

end
end ConjectureE.ComparisonTheory.Trace
