import ConjectureE.ComparisonTheory.CurveRepresent

/-! # Canonical primitives on saturated opens with trivial fibre characters -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter
open Direct Cohomology Excision
open Subdivision hiding sub
open scoped Simplicial

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {q : Y ⟶ C} {g : Y ⟶ X}
    {h : C ⟶ B} {s : C ⟶ Y} {K : Type} [CommRing K] {n k : ℕ}

variable {F G : TopCat.{0}} {U V W : Set B} {P Q : Set C}

open Lefschetz.Support (sub emb range_sub cut_sub Vanishes vanishes_iff)
open CategoryTheory.Limits AlgebraicTopology
attribute [local instance high] Submodule.module Submodule.Quotient.module

variable {x : B} {r : B ⟶ X}

theorem glue_exact_on {ι : Type} (S : Set X) (T : ι → Set X) (v : ι → SC X K n)
    (ho : ∀ i, IsOpen (T i)) (hc : ∀ z ∈ S, ∃ i, z ∈ T i)
    (h : ∀ i j, Vanishes (v i - v j) (T i ∩ T j))
    (u : SC X K (n+1)) (hu : Vanishes (deriv u) S)
    (hv : ∀ i, Vanishes (u - deriv (v i)) (T i)) :
    ∃ t, Vanishes (u - deriv t) S := by
  let j := sub S
  obtain ⟨a,ha⟩ := glue_exact (fun i => j ⁻¹' T i) (fun i => cut j K n (v i))
    (fun i => (ho i).preimage j.hom.continuous) (fun z => hc z.val z.property)
    (fun i k => by rw [← map_sub]; exact vanish_pull (h i k) j (fun _ hx => hx))
    (cut j K (n+1) u) (by rw [← cut_deriv]; exact hu) (fun i => by
      rw [← cut_deriv,← map_sub]; exact vanish_pull (hv i) j (fun _ hx => hx))
  obtain ⟨t,ht⟩ := extend_singular (emb S).injective K n a
  refine ⟨t,?_⟩
  unfold Lefschetz.Support.Vanishes
  rw [map_sub,cut_deriv,show cut (sub S) K n t = a from ht]
  exact sub_eq_zero.mpr ha.symm

variable [StronglyLocallyContractibleSpace B]
    {A : SC X K 1 →ₗ[K] SC X K 0}
    (hf : LocalProduct f) (hr : r ≫ f = 𝟙 B)
    (hA : Vertical f r A) (hz : ∀ b, Subsingleton (Singular (fibre f b) K 1))

include hf hr hA hz in
theorem adjust_vanish (ho : IsOpen U) {v : SC X K 1}
    (hv : Vanishes (deriv v) (f ⁻¹' U)) :
    Vanishes (adjust f r A v) (f ⁻¹' U) := by
  apply small_one
  · rw [adjust_deriv]
    exact vanish_away hr hv
  intro z hw
  obtain ⟨Q,hQ,w,hv⟩ := tube_exact (n := 0) hf (f z) (ho.mem_nhds hw) hv
    (fun a _ => (hz (f z)).elim _ _)
  exact ⟨f ⁻¹' Q,f.hom.continuous.continuousAt hQ,hA.exact hr hv⟩

include hf hr hA hz in
theorem tube_primitive (ho : IsOpen U) (v : SC X K 2)
    (hn : away f r K 2 v = v) (hv : Vanishes (deriv v) (f ⁻¹' U))
    (h : ∀ b ∈ U, ∀ c : cocycles (chains (fibre f b)) K 2,
      c.val = cut (atFibre f b) K 2 v → cls c = 0) :
    ∃ t, Vanishes (v - deriv t) (f ⁻¹' U) := by
  have H (z : U) : ∃ W : Set B, IsOpen W ∧ z.val ∈ W ∧
      ∃ w, Vanishes (v - deriv w) (f ⁻¹' W) := by
    obtain ⟨Q,hQ,w,hw⟩ := tube_exact (n := 1) hf z.val (ho.mem_nhds z.property) hv
      (h z.val z.property)
    exact ⟨interior Q,isOpen_interior,mem_interior_iff_mem_nhds.mpr hQ,
      w,hw.mono (Set.preimage_mono interior_subset)⟩
  choose T hT ht w hw using H
  refine glue_exact_on (n := 1) _ (fun z => f ⁻¹' T z) (fun z => adjust f r A (w z))
    (fun z => (hT z).preimage f.hom.continuous)
    (fun z h => ⟨⟨f z,h⟩,ht _⟩) ?_ v hv ?_
  · intro i j
    rw [← adjust_sub]
    exact adjust_vanish hf hr hA hz ((hT i).inter (hT j)) (primitive_overlap (hw i) (hw j))
  intro i
  have H' := vanish_away hr (hw i)
  rwa [map_sub,hn,← adjust_deriv f r A] at H'

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
