import ConjectureE.GeometricCohomology.DeRham.Wedge

/-! # Wedge and cup multiplication as shifted comparison maps -/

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

variable [CompactSpace X] [T2Space X]

omit [CompactSpace X] [T2Space X] in
theorem wedge_zero_right (u : Form a U n) {k : ℕ} (h : n + m = k := by omega) :
    wedgeAt k u (0 : Form a U m) h = 0 :=
  Form.ext fun x _ => Alt.wedge_zero_right (u.val x) h

omit [CompactSpace X] [T2Space X] in
theorem wedge_zero_left (v : Form a U m) {k : ℕ} (h : n + m = k := by omega) :
    wedgeAt k (0 : Form a U n) v h = 0 :=
  Form.ext fun x _ => Alt.wedge_zero_left (v.val x) h

end DeRham

end
end ConjectureE.GeometricCohomology
