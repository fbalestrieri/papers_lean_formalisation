import ConjectureE.ComparisonTheory.CurvePrimitive

/-! # Annihilating closed one-cochains after normalization -/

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

include hs hq hA hz in
theorem kill_pull (ho : IsOpen U) {u : SC X K 1} (hu : Vanishes (deriv u) (f ⁻¹' U)) :
    Vanishes (adjust q s A (cut g K 1 u)) (q ⁻¹' (h ⁻¹' U)) := by
  apply small_one
  · rw [adjust_deriv,← cut_deriv]
    exact vanish_away hs (over_vanish w hu)
  · intro z hw
    obtain ⟨Q,hQ,v,hv⟩ := local_pull (n := 0) w hq (q z) (ho.mem_nhds hw) hu (hz (q z))
    exact ⟨q ⁻¹' Q,q.hom.continuous.continuousAt hQ,hA.exact hs hv⟩

include hs hq hA hz in
theorem one_primitive (u : SC X K 1) (hu : deriv u = 0) :
    ∃ v, deriv v = away q s K 1 (cut g K 1 u) := by
  have H := kill_pull w hs hq hA hz isOpen_univ
    (u := u) (by unfold Vanishes; rw [hu,map_zero])
  have he : adjust q s A (cut g K 1 u) = 0 := by
    apply simplex_ext (P := Sing Y)
    intro σ
    exact (vanishes_iff _ _).mp H σ (fun _ => Set.mem_univ _)
  exact ⟨A (cut g K 1 u),(sub_eq_zero.mp he).symm⟩

theorem primitive_overlap {u v : SC X K n} {a : SC X K (n+1)}
    (hu : Vanishes (a - deriv u) (f ⁻¹' U)) (hv : Vanishes (a - deriv v) (f ⁻¹' V)) :
    Vanishes (deriv (u-v)) (f ⁻¹' (U ∩ V)) := by
  have e := vanish_sub (hv.mono (Set.preimage_mono Set.inter_subset_right))
    (hu.mono (Set.preimage_mono Set.inter_subset_left))
  rw [deriv_sub]
  rwa [sub_sub_sub_cancel_left] at e

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
