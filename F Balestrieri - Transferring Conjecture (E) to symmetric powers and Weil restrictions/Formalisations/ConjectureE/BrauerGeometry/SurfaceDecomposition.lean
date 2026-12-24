import ConjectureE.BrauerGeometry.SurfaceEnergy
import ConjectureE.GeometricCohomology.SingularCohomology

/-! # The gradient decomposition on a compact Kähler surface -/

namespace ConjectureE.BrauerGeometry.Surface
noncomputable section

open GeometricCohomology GeometricCohomology.Jet.Smoothing GeometricCohomology.DeRham TopologicalSpace Module
open scoped ComplexConjugate ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

local notation "V" => Fin 2 → ℂ
local notation "A" n:arg => Alt (V) n
attribute [local instance] formGroup altGroup altSpace

open GeometricCohomology.Node.Cohomology

/-- Smooth local primitives are needed only through their closed one-forms. -/
def LocalPair {X : TopCat.{0}} {a : Atlas (V) X} (t : Form a ⊤ 1) : Prop :=
  ∀ x : X, ∃ P Q : (V) → A 1, ∀ z ∈ (a.chart x).source,
    ContDiffAt ℝ ∞ P z ∧ ContDiffAt ℝ ∞ Q z ∧
    extDeriv P z = 0 ∧ extDeriv Q z = 0 ∧
    a.inChart t.val x z = P z + twist 1 (Q z)

/-- The global decomposition used to split additive holomorphic cocycles. -/
def Decomposition : Prop :=
  ∀ {X : TopCat.{0}} [CompactSpace X] [T2Space X] {a : Atlas (V) X} {w : Form a ⊤ 2}
    (h : Structure a w), Subsingleton (Singular X ℝ 1) →
    ∀ t : Form a ⊤ 1, LocalPair t → ∃ f g : Form a ⊤ 0, t = h.pair f g

end
end ConjectureE.BrauerGeometry.Surface
