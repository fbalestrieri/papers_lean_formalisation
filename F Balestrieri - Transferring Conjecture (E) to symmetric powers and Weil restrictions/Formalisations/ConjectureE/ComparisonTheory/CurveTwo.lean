import ConjectureE.ComparisonTheory.CurveOne

/-! # Gluing normalized primitives over the base -/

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

variable [StronglyLocallyContractibleSpace C] {A : SC Y K 1 →ₗ[K] SC Y K 0}
    (w : g ≫ f = q ≫ h) (hs : s ≫ q = 𝟙 C) (hq : LocalProduct q)
    (hA : Vertical q s A) (hz : ∀ y, ∀ a, restrict (onFibre w y) K 1 a = 0)

variable [StronglyLocallyContractibleSpace B]

omit [StronglyLocallyContractibleSpace C] in
theorem primitive_cover (hf : LocalProduct f)
    (h₂ : ∀ x, Subsingleton (Singular (fibre f x) K 2))
    (u : SC X K 2) (hu : deriv u = 0) (x : B) :
    ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ ∃ v, Vanishes (u - deriv v) (f ⁻¹' U) := by
  haveI := h₂ x
  obtain ⟨Q,hQ,v,hv⟩ := tube_exact (n := 1) hf x univ_mem (u := u)
    (by unfold Vanishes; rw [hu,map_zero]) (fun a _ => Subsingleton.elim _ _)
  exact ⟨interior Q,isOpen_interior,mem_interior_iff_mem_nhds.mpr hQ,
    v,hv.mono (Set.preimage_mono interior_subset)⟩

omit [StronglyLocallyContractibleSpace B] [StronglyLocallyContractibleSpace C] in
theorem glue_exact {ι : Type} (S : ι → Set Y) (v : ι → SC Y K n)
    (ho : ∀ i, IsOpen (S i)) (hc : ∀ z, ∃ i, z ∈ S i)
    (h : ∀ i j, Vanishes (v i - v j) (S i ∩ S j))
    (u : SC Y K (n+1)) (hu : deriv u = 0)
    (hv : ∀ i, Vanishes (u - deriv (v i)) (S i)) : ∃ t, deriv t = u := by
  obtain ⟨r,hr⟩ := small_glue S v h
  have hd : deriv (u - deriv r) = 0 := by
    rw [deriv_sub,hu,show deriv (deriv r) = 0 from d_d _ _ _,sub_zero]
  have H (z : Y) : ∃ V ∈ 𝓝 z, Vanishes (u - deriv r) V := by
    obtain ⟨i,hi⟩ := hc z
    refine ⟨S i,(ho i).mem_nhds hi,?_⟩
    have e := vanish_sub (hv i) (hr i).deriv
    rwa [deriv_sub,sub_sub_sub_cancel_right] at e
  obtain ⟨_,t,_,_,ht⟩ := small_cycle hd H
  exact ⟨t + r,by rw [deriv_add,ht,sub_add_cancel]⟩

include hs hq hA hz in
theorem two_primitive (hf : LocalProduct f)
    (h₂ : ∀ x, Subsingleton (Singular (fibre f x) K 2))
    (u : SC X K 2) (hu : deriv u = 0) :
    ∃ v, deriv v = away q s K 2 (cut g K 2 u) := by
  choose U ho hc v hv using primitive_cover hf h₂ u hu
  let S (x : B) := q ⁻¹' (h ⁻¹' U x)
  let r (x : B) := adjust q s A (cut g K 1 (v x))
  refine glue_exact (n := 1) S r (fun x => ((ho x).preimage h.hom.continuous).preimage
    q.hom.continuous) (fun z => ⟨_,hc (h (q z))⟩) ?_ _ ?_ ?_
  · intro x y
    have e := kill_pull w hs hq hA hz ((ho x).inter (ho y)) (primitive_overlap (hv x) (hv y))
    rw [map_sub,adjust_sub] at e
    exact e
  · rw [away_deriv,← cut_deriv,hu,map_zero,map_zero]
  · intro x
    have e := vanish_away hs (over_vanish w (hv x))
    rw [map_sub,cut_deriv,map_sub,← adjust_deriv q s A] at e
    exact e

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
