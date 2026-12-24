import ConjectureE.GeometricCohomology.DeRham.FineResolution
import ConjectureE.GeometricCohomology.DeRham.SingularResolution
import Mathlib.Geometry.Manifold.ChartedSpace

/-! # Comparison of differential forms with singular cochains -/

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

namespace Atlas

variable (a : Atlas E X)
open Metric
include a

theorem strongly_contractible : StronglyLocallyContractibleSpace X := by
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro S hs
  obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp hs
  obtain ⟨V,hv,h,r,hr,ht,e⟩ := local_ball a (show x ∈ (⟨U,oU⟩ : Opens X) from hx)
  refine ⟨V,V.isOpen.mem_nhds hv,?_,Set.Subset.trans h hU⟩
  have he : a.chart x '' ball (a.centre x) r = (V : Set X) := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun z hz => ((e z).mp hz).2)) ?_
    intro y hy
    exact ⟨(a.chart x).symm y,(e _).mpr ⟨(a.chart x).map_target (ht hy),
      ((a.chart x).right_inv (ht hy)).symm ▸ hy⟩,(a.chart x).right_inv (ht hy)⟩
  exact ((a.chart x).homeomorphOfImageSubsetSource
    (fun z hz => ((e z).mp hz).1) he).contractibleSpace_iff.mp
      ((convex_ball _ _).contractibleSpace ⟨_,mem_ball_self hr⟩)

theorem contractible : LocallyContractibleSpace X := by
  haveI := a.strongly_contractible
  exact StronglyLocallyContractibleSpace.locallyContractible

theorem metrizable [CompactSpace X] [T2Space X] [FiniteDimensional ℝ E] : MetrizableSpace X := by
  letI : ChartedSpace E X :=
    ⟨Set.univ,fun x => (a.chart x).symm,a.mem,fun _ => Set.mem_univ _⟩
  haveI := ChartedSpace.secondCountable_of_sigmaCompact E X
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable X

end Atlas

variable [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X]

def compare (a : Atlas E X) :
    Local.Comparison (Local.smooth a) (Local.singular a.contractible) :=
  haveI := a.metrizable
  Local.Comparison.compare _ _ Local.cochain_interpolate

open Node Node.Cohomology Node.Subdivision

abbrev cochain (a : Atlas E X) (n : ℕ) : Form a ⊤ n →ₗ[ℝ] SC X ℝ n :=
  (compare a).map n

theorem cochain_closed {u : Form a ⊤ n} (hu : d a ⊤ n u = 0) :
    Local.Zero (A := Local.cochains X (n+1)) (Subdivision.deriv (cochain a n u)) := by
  intro x
  have he := (compare a).comm n u x
  apply he.symm.zero
  change cochain a (n+1) (d a ⊤ n u) ∈ (Local.cochains X (n+1)).van x
  rw [hu,map_zero]
  exact Submodule.zero_mem _

end DeRham

end
end ConjectureE.GeometricCohomology
