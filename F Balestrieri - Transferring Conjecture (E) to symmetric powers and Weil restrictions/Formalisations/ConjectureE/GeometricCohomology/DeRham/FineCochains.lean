import ConjectureE.GeometricCohomology.DeRham.Cochains
import Mathlib.Topology.Compactness.Paracompact

/-! # Finite partitions on singular cochains -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
namespace Local

variable {X Y Z : TopCat.{0}} {x y : X}

open Lefschetz.Support Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial
variable {n m : ℕ}

theorem weight_off (g : X → ℝ) (n : ℕ) {V : Set X} (hV : IsOpen V)
    (hg : ∀ y ∈ V, g y = 0) (hx : x ∈ V) (u : SC X ℝ n) :
    weight g n u ∈ (cochains X n).van x := by
  refine outside.mpr ⟨V,hV,hx,(vanishes_iff _ _).mpr ?_⟩
  intro σ hσ
  rw [weight_eval,hg _ (hσ (vertices n 0)),zero_mul]

theorem weight_total (I : Finset X) (g : X → X → ℝ) (hg : ∀ x, ∑ i ∈ I, g i x = 1)
    (u : SC X ℝ n) :
    ∑ i ∈ I, weight (g i) n u = u := by
  apply simplex_ext (P := Sing X)
  intro σ
  rw [LinearMap.sum_apply]
  refine (Finset.sum_congr rfl fun i _ => weight_eval (g i) u σ).trans ?_
  rw [← Finset.sum_mul,hg,one_mul]
  rfl

theorem cochains_fine (X : TopCat.{0}) [CompactSpace X] [T2Space X] (n : ℕ) :
    Fine (cochains X n) := by
  classical
  intro U hu
  choose V hv hc hs using fun x => exists_mem_nhds_isClosed_subset
    ((U x).isOpen.mem_nhds (hu x))
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (V x))
    (fun _ => isOpen_interior) (fun x _ => Set.mem_iUnion.mpr
      ⟨x,mem_interior_iff_mem_nhds.mpr (hv x)⟩)
  choose k hk hx using fun x => Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
  let g := fun i y => if k y = i then (1:ℝ) else 0
  have hg (x : X) : ∑ i ∈ I, g i x = 1 := by simp [g,hk x]
  refine ⟨I,fun i => weight (g i) n,fun _ => weight_local _ _,?_,?_,weight_total I g hg⟩
  · intro i x hxi
    have h : x ∉ V i := mt (fun h => hs i h) hxi
    filter_upwards [(hc i).isOpen_compl.eventually_mem h] with y hy
    intro v
    exact weight_off (g i) n (hc i).isOpen_compl (fun z hz =>
      if_neg (fun e : k z = i => hz (e ▸ interior_subset (hx z)))) hy v
  · intro i hi
    apply LinearMap.ext
    intro v
    apply simplex_ext (P := Sing X)
    intro σ
    refine (weight_eval (g i) v σ).trans ?_
    rw [show ∀ x, g i x = 0 from fun x => if_neg (fun e : k x = i => hi (e ▸ hk x)),
      zero_mul]
    rfl

end Local
end DeRham

end
end ConjectureE.GeometricCohomology
