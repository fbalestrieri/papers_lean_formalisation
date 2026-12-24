import ConjectureE.GeometricCohomology.DeRham.Class

/-! # The real de Rham theorem on a compact smooth manifold -/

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

open Metric
variable [FiniteDimensional ℝ E]

open Node Node.Cohomology Node.Subdivision
variable [CompactSpace X] [T2Space X]

set_option synthInstance.maxSize 512

theorem class_zero (u : Closed a (n+1)) :
    classMap a (n+1) u = 0 ↔ ∃ v, d a ⊤ n v = u.val := by
  rw [class_zero_iff]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,(sub_eq_zero.mp ((Local.zero_form _).mp hv)).symm⟩
  rintro ⟨v,hv⟩
  exact ⟨v,(Local.zero_form _).mpr (sub_eq_zero.mpr hv.symm)⟩

end DeRham

end
end ConjectureE.GeometricCohomology
