import ConjectureE.GeometricCohomology.Jets.PartitionControl

/-! # Multiplication by a fixed smooth form and perturbation of limits -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

namespace Smoothing

open MeasureTheory Topology Filter Metric Set
open scoped ContDiff Convolution Topology
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

open DeRham TopologicalSpace Module
open scoped Pointwise
variable {X : TopCat.{0}} {a : Atlas E X} {x : X} {n m k : ℕ}

attribute [local instance] formGroup altGroup altSpace
open Multiplier
variable {ι : Type} {l : Filter ι} {b : DeRham.Partition a}

def leftWedge (p : Form a ⊤ m) (hk : m+n=k) : Multiplier a n k where
  act := wedgeLinear k a ⊤ m n hk p
  coeff := fun x z => Alt.wedgeMap E m n k hk (a.inChart p.val x z)
  smooth := fun x z hz =>
    (Alt.wedgeMap E m n k hk).contDiff.comp_contDiffAt z (Form.smooth p x hz trivial)
  equation := fun w x z _ => congrFun (wedge_chart p w x hk) z

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
