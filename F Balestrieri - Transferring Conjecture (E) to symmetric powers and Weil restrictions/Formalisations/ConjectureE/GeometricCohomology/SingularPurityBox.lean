import ConjectureE.GeometricCohomology.SingularPurityNormal
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! # Product charts for a smooth closed subset -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Purity

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}

open Cohomology Excision SingularSheaf
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

variable {a b c : ℕ}

open Metric
open scoped unitInterval
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {U V W : Opens X}

/-- A whole product of a tangent and normal space identifying an
open of the ambient space with its distinguished open complement. -/
structure Box (U V : Opens X) (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] where
  chart : (E × F) ≃ₜ V
  condition : ∀ z, (chart z).val ∈ U ↔ z.2 ≠ 0

/-- Coordinates centred at a point of the closed support. -/
structure Flat (U : Opens X) (x : X) (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] where
  chart : OpenPartialHomeomorph (E × F) X
  mem : 0 ∈ chart.source
  centre : chart 0 = x
  condition : ∀ z ∈ chart.source, chart z ∈ U ↔ z.2 ≠ 0

def ballHomeo (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    E ≃ₜ ball (0 : E) r := by
  let c := OpenPartialHomeomorph.univBall (0 : E) r
  exact ((Homeomorph.Set.univ E).symm.trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source _ _).symm).trans
      c.toHomeomorphSourceTarget)).trans
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target _ hr))

theorem ballHomeo_shrink {r : ℝ} (hr : 0 < r) (z : E) :
    ∃ a : ℝ, 0 < a ∧ (ballHomeo E hr z).val = a • z := by
  refine ⟨r * (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹,by positivity,?_⟩
  change OpenPartialHomeomorph.univBall (0 : E) r z = _
  rw [OpenPartialHomeomorph.univBall,dif_pos hr,mul_smul]
  change r • ((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z) + (0 : E) = _
  rw [add_zero]

theorem Flat.refine {x : X} (c : Flat U x E F) (hx : x ∈ V) :
    ∃ (W : Opens X) (_ : x ∈ W) (_ : W ≤ V), Nonempty (Box U W E F) := by
  have he : c.chart 0 ∈ V := c.centre.symm ▸ hx
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (c.chart.open_source.mem_nhds c.mem)
      ((c.chart.continuousAt c.mem).preimage_mem_nhds (V.isOpen.mem_nhds he)))
  have hs : ball (0 : E × F) r ⊆ c.chart.source := fun _ hz => (h hz).1
  let W : Opens X := ⟨c.chart '' ball 0 r,c.chart.isOpen_image_of_subset_source isOpen_ball hs⟩
  let e : (E × F) ≃ₜ W := (ballHomeo (E × F) hr).trans (c.chart.homeomorphOfImageSubsetSource hs rfl)
  refine ⟨W,⟨0,mem_ball_self hr,c.centre⟩,Set.image_subset_iff.mpr (fun z hz => (h hz).2),
    ⟨⟨e,fun z => ?_⟩⟩⟩
  change c.chart (ballHomeo (E × F) hr z).val ∈ U ↔ _
  rw [c.condition _ (hs (ballHomeo (E × F) hr z).property)]
  obtain ⟨a,ha,ha'⟩ := ballHomeo_shrink hr z
  rw [ha']
  change a • z.2 ≠ 0 ↔ z.2 ≠ 0
  simp [ha.ne']

end Node.Purity

end
end ConjectureE.GeometricCohomology
