import ConjectureE.BrauerGeometry.ProductShear
import ConjectureE.BrauerGeometry.ProductModulus
import ConjectureE.BrauerGeometry.ProductPowers

/-! # Purity for a union of pairwise diagonals in an ordered power -/

open CategoryTheory TopologicalSpace Topology Filter
namespace ConjectureE.BrauerGeometry.Ordered.Topological
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.BundleLeray
open Direct Cohomology Excision
open Subdivision hiding sub
open scoped Simplicial
open Lefschetz.Support (sub emb range_sub cut_sub Vanishes vanishes_iff)
open CategoryTheory.Limits AlgebraicTopology
attribute [local instance high] Submodule.module Submodule.Quotient.module

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {s : B ⟶ X}
    {K : Type} [CommRing K] {n r : ℕ}

open Purity
variable {ι E M : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [FiniteDimensional ℝ E]

theorem full_range (i : Y ⟶ X) (hi : IsOpenEmbedding i) (hs : Function.Surjective i)
    (K : Type) [CommRing K] (r : ℕ) : Function.Bijective (restrict i K r) := by
  let e : Y ≃ₜ X := Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective i ⟨hi.injective,hs⟩) i.hom.continuous hi.isOpenMap
  let j : X ⟶ Y := TopCat.ofHom ⟨e.symm,e.symm.continuous⟩
  have H : i ≫ j = 𝟙 Y := TopCat.ext e.symm_apply_apply
  have G : j ≫ i = 𝟙 X := TopCat.ext e.apply_symm_apply
  refine ⟨fun a b h => ?_,fun z => ⟨restrict j K r z,?_⟩⟩
  · have h' := congrArg (restrict j K r) h
    rwa [← restrict_comp,← restrict_comp,G,restrict_id,restrict_id] at h'
  rw [← restrict_comp,H,restrict_id]

theorem remove_pairs (dim : 4 ≤ Module.finrank ℝ E)
    (h : ∀ x : M, ∃ d : OpenPartialHomeomorph E M, x ∈ d.target)
    (S : Finset (ι × ι)) (hs : ∀ b ∈ S, b.1 ≠ b.2)
    [MetrizableSpace X] {g : X → ι → M} (hg : IsOpenEmbedding g)
    (i : Y ⟶ X) (hi : IsOpenEmbedding i)
    (hu : ∀ z, z ∈ Set.range i ↔ ∀ b ∈ S, g z b.1 ≠ g z b.2)
    (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ 2) :
    Function.Bijective (restrict i (ZMod n) r) := by
  classical
  induction S using Finset.induction_on generalizing X with
  | empty => exact full_range i hi (fun z => (hu z).mpr (by simp)) _ _
  | @insert b S hb ih =>
    let U : Opens X := ⟨{z | g z b.1 ≠ g z b.2},isOpen_ne_fun
      ((continuous_apply b.1).comp hg.continuous) ((continuous_apply b.2).comp hg.continuous)⟩
    have H := purity (smooth_pair dim hg h (hs b (Finset.mem_insert_self _ _)) U
        (fun _ => Iff.rfl)) hn hr hr'
    let j : Y ⟶ space (U : Set X) := TopCat.ofHom ⟨fun z =>
      ⟨i z,(hu (i z)).mp ⟨z,rfl⟩ b (Finset.mem_insert_self _ _)⟩,i.hom.continuous.subtype_mk _⟩
    have hU : IsOpenEmbedding (includeOpen U) := U.isOpen.isOpenEmbedding_subtypeVal
    have hj : IsOpenEmbedding j := IsOpenEmbedding.of_comp _ hU hi
    have e (z : space (U : Set X)) :
        z ∈ Set.range j ↔ ∀ a ∈ S, (g ∘ includeOpen U) z a.1 ≠ (g ∘ includeOpen U) z a.2 := by
      constructor
      · rintro ⟨w,rfl⟩ a ha
        exact (hu (i w)).mp ⟨w,rfl⟩ a (Finset.mem_insert_of_mem ha)
      intro hz
      have hz' : z.val ∈ Set.range i := (hu _).mpr (by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl|ha
        · exact z.property
        exact hz a ha)
      obtain ⟨w,hw⟩ := hz'
      exact ⟨w,Subtype.ext hw⟩
    have hS (a) (ha : a ∈ S) := hs a (Finset.mem_insert_of_mem ha)
    haveI : MetrizableSpace (space (U : Set X)) := hU.isEmbedding.metrizableSpace
    have hc := (ih hS (hg.comp hU) j hj e).comp H
    exact (show (restrict i (ZMod n) r : _ → _) =
      restrict j (ZMod n) r ∘ restrict (includeOpen U) (ZMod n) r from
      funext (restrict_comp j (includeOpen U))) ▸ hc

theorem distinct (dim : 4 ≤ Module.finrank ℝ E)
    (h : ∀ x : M, ∃ d : OpenPartialHomeomorph E M, x ∈ d.target)
    [MetrizableSpace X] {g : X → ι → M} (hg : IsOpenEmbedding g)
    (i : Y ⟶ X) (hi : IsOpenEmbedding i)
    (hu : ∀ z, z ∈ Set.range i ↔ Function.Injective (g z))
    (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ 2) :
    Function.Bijective (restrict i (ZMod n) r) := by
  classical
  let S := (Finset.univ : Finset (ι × ι)).filter (fun b => b.1 ≠ b.2)
  apply remove_pairs dim h S (fun _ hb => (Finset.mem_filter.mp hb).2) hg i hi _ hn hr hr'
  intro z
  rw [hu]
  constructor
  · intro hx b hb
    exact hx.ne (Finset.mem_filter.mp hb).2
  intro hx a b he
  by_contra hab
  exact hx (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩) he

theorem ordered [MetrizableSpace X] [PathConnectedSpace X] [MetrizableSpace (ι → X)]
    [PathConnectedSpace (ι → X)] [StronglyLocallyContractibleSpace (ι → X)]
    (dim : 4 ≤ Module.finrank ℝ E)
    (h : ∀ x : X, ∃ d : OpenPartialHomeomorph E X, x ∈ d.target)
    (i : Y ⟶ power ι X) (hi : IsOpenEmbedding i)
    (hu : ∀ z, z ∈ Set.range i ↔ Function.Injective z)
    (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ 2)
    (hz : Subsingleton (Singular X (ZMod n) 1)) :
    Function.Bijective (fun u : ι → Singular X (ZMod n) r =>
      ∑ j, restrict (i ≫ proj X j) (ZMod n) r (u j)) := by
  haveI : MetrizableSpace (power ι X) := inferInstanceAs (MetrizableSpace (ι → X))
  have hs := distinct dim h (g := fun z : power ι X => z)
    IsOpenEmbedding.id i hi hu hn hr hr'
  have hf := sum_bijective (ι := ι) hz hr hr'
  have H := hs.comp hf
  simpa only [Function.comp_def,map_sum,restrict_comp] using H

end
end ConjectureE.BrauerGeometry.Ordered.Topological
