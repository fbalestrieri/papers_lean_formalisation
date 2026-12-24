import ConjectureE.GeometricCohomology.Restriction.TopVanishing
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Four-manifold charts and supported cohomology -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [Field K] [Field L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

variable {A B D : Set X}

theorem chart_at (e : OpenPartialHomeomorph X Model) {x : X} (hx : x ∈ e.source)
    (hA : IsOpen A) (ha : x ∈ A) : ∃ U, Chart U ∧ x ∈ U ∧ U ⊆ A := by
  let V := A ∩ e.source
  have hv : x ∈ V := ⟨ha,hx⟩
  have h := e.isOpen_image_of_subset_source (hA.inter e.open_source) Set.inter_subset_right
  obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp h (e x) ⟨x,hv,rfl⟩
  let g := OpenPartialHomeomorph.univBall (e x) r
  let f := g.trans e.symm
  have ht : g.target ⊆ e.target := by
    rw [show g.target = _ from OpenPartialHomeomorph.univBall_target (e x) hr]
    exact he.trans (Set.image_subset_iff.mpr fun _ hy => e.map_source hy.2)
  have hs : f.source = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    have hz : z ∈ g.source := by rw [show g.source = _ from
      OpenPartialHomeomorph.univBall_source (e x) r]; exact Set.mem_univ _
    exact ⟨hz,ht (g.map_source hz)⟩
  let i : Model ≃ₜ f.source := (Homeomorph.Set.univ Model).symm.trans (Homeomorph.setCongr hs.symm)
  let a : ambient ⟶ X :=
    TopCat.ofHom ⟨f.source.restrict f ∘ i,
      f.isOpenEmbedding_restrict.continuous.comp i.continuous⟩
  refine ⟨_,⟨a,f.isOpenEmbedding_restrict.comp i.isOpenEmbedding,rfl⟩,?_,?_⟩
  · refine ⟨0,?_⟩
    change e.symm (OpenPartialHomeomorph.univBall (e x) r 0) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero,e.left_inv hx]
  rintro _ ⟨y,rfl⟩
  have hy : g y ∈ g.target := g.map_source (by rw [show g.source = _ from
    OpenPartialHomeomorph.univBall_source (e x) r]; exact Set.mem_univ _)
  rw [show g.target = _ from OpenPartialHomeomorph.univBall_target (e x) hr] at hy
  obtain ⟨z,hz,hzy⟩ := he hy
  change e.symm (g y) ∈ A
  rw [← hzy,e.left_inv hz.2]
  exact hz.1

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
