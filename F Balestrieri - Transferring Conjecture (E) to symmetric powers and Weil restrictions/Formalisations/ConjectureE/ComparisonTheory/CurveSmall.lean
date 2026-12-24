import ConjectureE.ComparisonTheory.CurveNormalize

/-! # Small singular cochains in low degrees -/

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

theorem small_cycle {u : SC X K (n+1)} (hu : deriv u = 0)
    (h : ∀ x, ∃ U ∈ 𝓝 x, Vanishes u U) :
    ∃ (𝒰 : Set (Set X)) (v : SC X K n), Covers 𝒰 ∧ Negligible 𝒰 v ∧ deriv v = u := by
  let 𝒰 : Set (Set X) := {U | IsOpen U ∧ Vanishes u U}
  have hc : Covers 𝒰 := by
    refine ⟨fun _ h => h.1,fun x => ?_⟩
    obtain ⟨U,hU,hv⟩ := h x
    exact ⟨interior U,⟨isOpen_interior,hv.mono interior_subset⟩,mem_interior_iff_mem_nhds.mpr hU⟩
  have hn : Negligible 𝒰 u := by
    rintro σ ⟨U,hU,hσ⟩
    exact (vanishes_iff _ _).mp hU.2 σ hσ
  obtain ⟨v,hv,he⟩ := hn.exact hc hu
  exact ⟨𝒰,v,hc,hv,he⟩

/-- A closed one-cochain which vanishes locally vanishes on all
singular paths, including those not contained in any one chart. -/
theorem small_one {u : SC X K 1} {S : Set X} (hu : Vanishes (deriv u) S)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, Vanishes u U) : Vanishes u S := by
  have hd : deriv (cut (sub S) K 1 u) = 0 := by rw [← cut_deriv]; exact hu
  have hc (z : space S) : ∃ U ∈ 𝓝 z, Vanishes (cut (sub S) K 1 u) U := by
    obtain ⟨U,hU,hv⟩ := h z.val z.property
    exact ⟨sub S ⁻¹' U,(sub S).hom.continuous.continuousAt hU,
      vanish_pull hv _ (fun _ hx => hx)⟩
  obtain ⟨𝒰,v,ho,hv,he⟩ := small_cycle (n := 0) hd hc
  have e : v = 0 := by
    apply simplex_ext (P := Sing (space S))
    intro σ
    obtain ⟨W,hW,hw⟩ := ho.2 (morph σ default)
    exact hv σ ⟨W,hW,fun t => Subsingleton.elim (ULift.up t : Domain 0) default ▸ hw⟩
  unfold Vanishes
  rw [← he,e]
  exact map_zero _

theorem small_glue {ι : Type} (S : ι → Set X) (v : ι → SC X K n)
    (h : ∀ i j, Vanishes (v i - v j) (S i ∩ S j)) :
    ∃ u : SC X K n, ∀ i, Vanishes (u - v i) (S i) := by
  have he (σ : (Sing X) _⦋n⦌) : ∃ t, ∀ i, Inside (S i) σ →
      t = v i (simplex (Sing X) σ) := by
    by_cases hσ : ∃ i, Inside (S i) σ
    · obtain ⟨i,hi⟩ := hσ
      refine ⟨v i (simplex (Sing X) σ),fun j hj => ?_⟩
      exact sub_eq_zero.mp ((vanishes_iff _ _).mp (h i j) σ (fun t => ⟨hi t,hj t⟩))
    exact ⟨0,fun i hi => False.elim (hσ ⟨i,hi⟩)⟩
  choose t ht using he
  refine ⟨assign (Sing X) t,fun i => (vanishes_iff _ _).mpr ?_⟩
  intro σ hσ
  exact sub_eq_zero.mpr ((assign_simplex (Sing X) t σ).trans (ht σ i hσ))

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
