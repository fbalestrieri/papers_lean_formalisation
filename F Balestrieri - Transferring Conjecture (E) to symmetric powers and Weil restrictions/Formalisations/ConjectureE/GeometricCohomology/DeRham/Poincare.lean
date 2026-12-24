import ConjectureE.GeometricCohomology.DeRham.Convex
import ConjectureE.GeometricCohomology.DeRham.Transport
import ConjectureE.GeometricCohomology.DeRham.Restriction

/-! # Local exactness of smooth forms in positive degrees -/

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

theorem local_ball (a : Atlas E X) (hx : x ∈ U) :
    ∃ (V : Opens X) (_ : x ∈ V) (_ : V ≤ U) (r : ℝ), 0 < r ∧
      (V : Set X) ⊆ (a.chart x).target ∧
      ∀ z, z ∈ ball (a.centre x) r ↔ z ∈ (a.chart x).source ∧ a.chart x z ∈ V := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (Form.near (a.centre_mem x) ((a.chart_centre x).symm ▸ hx))
  let S := ball (a.centre x) r
  have hs : S ⊆ (a.chart x).source := fun _ hz => (h hz).1
  let V : Opens X :=
    ⟨a.chart x '' S,(a.chart x).isOpen_image_of_subset_source isOpen_ball hs⟩
  refine ⟨V,⟨a.centre x,mem_ball_self hr,a.chart_centre x⟩,
    Set.image_subset_iff.mpr (fun z hz => (h hz).2),r,hr,?_,fun z => ?_⟩
  · exact Set.image_subset_iff.mpr fun _ hz => (a.chart x).map_source (hs hz)
  constructor
  · intro hz
    exact ⟨hs hz,⟨z,hz,rfl⟩⟩
  rintro ⟨hz,t,ht,he⟩
  exact ((a.chart x).injOn (hs ht) hz he) ▸ ht

theorem local_primitive [FiniteDimensional ℝ E] (w : Form a U (n+1)) (hw : d a U (n+1) w = 0)
    (hx : x ∈ U) :
    ∃ (V : Opens X) (_ : x ∈ V) (h : V ≤ U) (v : Form a V n), d a V n v = res a h (n+1) w := by
  obtain ⟨V,hV,h,r,hr,ht,he⟩ := local_ball a hx
  let S := ball (a.centre x) r
  have hs (z) (hz : z ∈ S) : ContDiffAt ℝ ∞ (a.inChart w.val x) z :=
    Form.smooth w x ((he z).mp hz).1 (h ((he z).mp hz).2)
  have hc (z) (hz : z ∈ S) : extDeriv (a.inChart w.val x) z = 0 := by
    rw [← d_chart w ((he z).mp hz).1 (h ((he z).mp hz).2),hw]
    rfl
  obtain ⟨f,hf,hg⟩ := Tube.poincare isOpen_ball (convex_ball _ _) (mem_ball_self hr) hs hc
  let v : Form a V n :=
    ⟨transport a x V f,transport_mem ht (fun z hz hu => hf z ((he z).mpr ⟨hz,hu⟩))⟩
  refine ⟨V,hV,h,v,chart_ext ht (fun z hz hu => ?_)⟩
  have he' : a.inChart v.val x =ᶠ[𝓝 z] f :=
    (Form.near hz hu).mono fun _ ht => transport_chart ht.1 ht.2
  rw [d_chart v hz hu,he'.extDeriv_eq,hg _ ((he z).mpr ⟨hz,hu⟩),Atlas.inChart,
    Atlas.inChart,res_apply w h hu]

end DeRham

end
end ConjectureE.GeometricCohomology
