import ConjectureE.ComparisonTheory.TracePrimePurity
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Local normal coordinates for a pair diagonal -/

open CategoryTheory TopologicalSpace Topology Filter
namespace ConjectureE.BrauerGeometry.Ordered.Topological
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open GeometricCohomology GeometricCohomology.Node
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
    [TopologicalSpace M] {i j : ι}

abbrev other (j : ι) := {l : ι // l ≠ j}

def shear [DecidableEq ι] (a : ι → E) (hij : i ≠ j) :
    ((other j → E) × E) ≃ₜ (ι → E) where
  toFun z l := if e : l = j then z.2 + (z.1 ⟨i,hij⟩ + a i) else z.1 ⟨l,e⟩ + a l
  invFun u := (fun l => u l.val - a l.val,u j - u i)
  left_inv z := by
    apply Prod.ext
    · funext l
      simp only [dif_neg l.property,add_sub_cancel_right]
    simp [hij]
  right_inv u := by
    funext l
    by_cases h : l = j
    · subst l
      simp
    simp [h]
  continuous_toFun := by
    apply continuous_pi
    intro l
    by_cases h : l = j
    · simp only [dif_pos h]
      fun_prop
    simp only [dif_neg h]
    fun_prop
  continuous_invFun := by fun_prop

omit [Fintype ι] [NormedSpace ℝ E] in
theorem shear_centre [DecidableEq ι] (a : ι → E) (hij : i ≠ j) (e : a i = a j) :
    shear a hij 0 = a := by
  funext l
  by_cases h : l = j
  · subst l
    simp [shear,e]
  simp [shear,h]

theorem smooth_pair [FiniteDimensional ℝ E] (dim : 4 ≤ Module.finrank ℝ E)
    {g : X → ι → M} (hg : IsOpenEmbedding g)
    (h : ∀ x : M, ∃ d : OpenPartialHomeomorph E M, x ∈ d.target)
    (hij : i ≠ j) (U : Opens X) (hu : ∀ z, z ∈ U ↔ g z i ≠ g z j) :
    SmoothSupport U 4 := by
  classical
  intro x hx
  haveI : Nonempty X := ⟨x⟩
  let k := hg.toOpenPartialHomeomorph g
  have e : g x i = g x j := not_ne_iff.mp (fun h => hx ((hu x).mpr h))
  choose d hd using h
  let f (l : ι) := d (g x l)
  let a (l : ι) := (f l).symm (g x l)
  have he : f i = f j := congrArg d e
  have ha : a i = a j := by unfold a; rw [he,e]
  let D := OpenPartialHomeomorph.pi (X := fun _ => E) (Y := fun _ => M) f
  let c := (shear a hij).toOpenPartialHomeomorph.trans D
  have hc : 0 ∈ c.source := by
    refine ⟨Set.mem_univ _,?_⟩
    change shear a hij 0 ∈ D.source
    rw [shear_centre a hij ha]
    exact fun l _ => (f l).map_target (hd _)
  have ec : c 0 = k x := by
    change D (shear a hij 0) = g x
    rw [shear_centre a hij ha]
    exact funext fun l => (f l).right_inv (hd _)
  have hi : x ∈ k.source := Set.mem_univ _
  refine ⟨other j → E,E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,dim,
    ⟨c.trans k.symm,⟨hc,?_⟩,?_,?_⟩⟩
  · change c 0 ∈ k.target
    rw [ec]
    exact k.map_source hi
  · rw [OpenPartialHomeomorph.trans_apply,ec,k.left_inv hi]
  intro z hz
  have H : c z ∈ k.target := hz.2
  rw [hu]
  change k (k.symm (c z)) i ≠ k (k.symm (c z)) j ↔ _
  rw [k.right_inv H]
  have hi : shear a hij z i ∈ (f i).source := hz.1.2 i trivial
  have hj : shear a hij z j ∈ (f j).source := hz.1.2 j trivial
  change f i (shear a hij z i) ≠ f j (shear a hij z j) ↔ _
  rw [← he] at hj ⊢
  rw [ne_eq,(f i).injOn.eq_iff hi hj]
  simp [shear,hij,eq_comm]

end
end ConjectureE.BrauerGeometry.Ordered.Topological
