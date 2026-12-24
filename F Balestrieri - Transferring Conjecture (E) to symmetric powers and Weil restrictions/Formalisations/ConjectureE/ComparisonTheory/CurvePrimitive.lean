import ConjectureE.ComparisonTheory.CurveSmall

/-! # From fibrewise exactness to local primitives -/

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

variable [StronglyLocallyContractibleSpace C]

theorem tube_exact (hq : LocalProduct q) (y : C) (hp : P ∈ 𝓝 y) {u : SC Y K (n+1)}
    (hu : Vanishes (deriv u) (q ⁻¹' P))
    (hz : ∀ a : cocycles (chains (fibre q y)) K (n+1),
      a.val = cut (sub (q ⁻¹' {y})) K (n+1) u → cls a = 0) :
    ∃ Q ∈ 𝓝 y, ∃ v : SC Y K n, Vanishes (u - deriv v) (q ⁻¹' Q) := by
  obtain ⟨Q,hQ,i,H⟩ := hq.basis hp K (n+1)
  have hy : y ∈ Q := mem_of_mem_nhds hQ
  let c : cocycles (chains (over q Q)) K (n+1) :=
    ⟨cut (sub (q ⁻¹' Q)) K (n+1) u,by
      change deriv (cut _ _ _ u) = 0
      rw [← cut_deriv]
      exact hu.mono (Set.preimage_mono i)⟩
  have he : cls c = 0 := by
    apply (H y hy).injective
    rw [map_zero]
    refine hz (cycleMap (push (atPoint q hy)) (RingHom.id _) _ c) ?_
    exact cut_sub (Set.preimage_mono (Set.singleton_subset_iff.mpr hy)) _
  obtain ⟨v,hv⟩ := (cls_zero c).mp he
  obtain ⟨z,hz⟩ := extend_singular (emb (q ⁻¹' Q)).injective K n v
  refine ⟨Q,hQ,z,?_⟩
  unfold Vanishes
  rw [map_sub,cut_deriv,show cut (sub (q ⁻¹' Q)) K n z = v from hz]
  exact sub_eq_zero.mpr hv.symm

omit [StronglyLocallyContractibleSpace C] in
theorem over_vanish (w : g ≫ f = q ≫ h) {u : SC X K n} (hu : Vanishes u (f ⁻¹' U)) :
    Vanishes (cut g K n u) (q ⁻¹' (h ⁻¹' U)) := by
  refine vanish_pull hu _ ?_
  intro z hz
  change f (g z) ∈ U
  rw [over_eq w]
  exact hz

theorem local_pull (w : g ≫ f = q ≫ h) (hq : LocalProduct q) (y : C)
    (hy : U ∈ 𝓝 (h y)) {u : SC X K (n+1)} (hu : Vanishes (deriv u) (f ⁻¹' U))
    (hz : ∀ a, restrict (onFibre w y) K (n+1) a = 0) :
    ∃ Q ∈ 𝓝 y, ∃ v : SC Y K n, Vanishes (cut g K (n+1) u - deriv v) (q ⁻¹' Q) := by
  refine tube_exact hq y (h.hom.continuous.continuousAt hy) ?_ ?_
  · rw [← cut_deriv]
    exact over_vanish w hu
  · intro a ha
    let c : cocycles (chains (fibre f (h y))) K (n+1) :=
      ⟨cut (sub (f ⁻¹' {h y})) K (n+1) u,by
        change deriv (cut _ _ _ u) = 0
        rw [← cut_deriv]
        exact hu.mono (Set.preimage_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hy)))⟩
    have he : a = cycleMap (push (onFibre w y)) (RingHom.id K) _ c := by
      apply Subtype.ext
      rw [ha,← cut_comp]
      exact cut_comp (onFibre w y) (sub (f ⁻¹' {h y})) u
    rw [he]
    exact hz (cls c)

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
