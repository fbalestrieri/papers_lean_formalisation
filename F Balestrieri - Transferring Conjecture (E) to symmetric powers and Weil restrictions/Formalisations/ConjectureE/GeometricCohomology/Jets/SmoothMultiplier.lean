import ConjectureE.GeometricCohomology.Jets.FormMultiplier

/-! # Obtaining smooth transformations of forms from their coordinate expressions -/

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

namespace Multiplier

variable (C : X → E → Alt E n →L[ℝ] Alt E m)

def Compatible : Prop :=
  ∀ (x : X) (z : E), z ∈ (a.chart x).source → ∀ v : Alt E n,
    (C (a.chart x z) (a.centre (a.chart x z)) v).compContinuousLinearMap
      (fderiv ℝ (a.transition x (a.chart x z)) z) =
    C x z (v.compContinuousLinearMap (fderiv ℝ (a.transition x (a.chart x z)) z))

variable (h : ∀ x z, z ∈ (a.chart x).source → ContDiffAt ℝ ∞ (C x) z)
    (hc : Compatible (a := a) C)

include h hc in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compatible_form (u : Form a ⊤ n) :
    (fun x => C x (a.centre x) (u.val x)) ∈ Form a ⊤ m := by
  refine ⟨fun _ h => False.elim (h trivial),fun x z hz _ => ?_⟩
  apply ((h x z hz).clm_apply (Form.smooth u x hz trivial)).congr_of_eventuallyEq
  filter_upwards [(a.chart x).open_source.eventually_mem hz] with t ht
  exact hc x t ht _

def ofCoeff : Multiplier a n m where
  act := {
    toFun := fun u => ⟨_,compatible_form C h hc u⟩
    map_add' := by
      intro u v
      apply Subtype.ext
      funext y
      exact map_add (C y (a.centre y)) _ _
    map_smul' := by
      intro r u
      apply Subtype.ext
      funext y
      exact map_smul (C y (a.centre y)) r _ }
  coeff := C
  smooth := h
  equation := fun u x z hz => hc x z hz (u.val _)

end Multiplier

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
