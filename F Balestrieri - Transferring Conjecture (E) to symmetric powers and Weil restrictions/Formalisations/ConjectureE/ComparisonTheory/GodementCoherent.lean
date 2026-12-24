import ConjectureE.ComparisonTheory.GodementPartition

/-! # Global cochains realizing coherent systems of germs -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

open CategoryTheory TopologicalSpace Lefschetz.Support
open Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial

namespace Co

variable {X Y Z : TopCat.{0}} {x y : X} {K L : Type} [CommRing K] [CommRing L]
    {n m : ℕ}

theorem take_surj [T2Space X] [ParacompactSpace X] (n : ℕ) :
    Function.Surjective (take X K n) := by
  classical
  intro t
  have ht (x : X) : ∃ v, ∀ᶠ y in 𝓝 x, germ y K n v = t.val y := t.property x
  choose v hv using ht
  let U := fun i => {x | germ x K n (v i) = t.val x}
  obtain ⟨k,hk,hf⟩ := selector U hv
  let u := assign (Sing X) (fun σ : (Sing X) _⦋n⦌ => v (k (start σ)) (simplex (Sing X) σ))
  refine ⟨u,Subtype.ext (funext fun x => ?_)⟩
  refine Eq.trans ?_ (hv x).self_of_nhds
  change germ x K n u = germ x K n (v x)
  obtain ⟨I,hI⟩ := hf x
  have hw (i : X) : ∃ W ∈ 𝓝 x, ∀ σ, Inside W σ → k (start σ) = i →
        v i (simplex (Sing X) σ) = v x (simplex (Sing X) σ) := by
    by_cases h : x ∈ U i
    · have he : germ x K n (v i) = germ x K n (v x) :=
        Eq.trans h (hv x).self_of_nhds.symm
      rw [← sub_eq_zero,← map_sub,germ_zero] at he
      obtain ⟨W,ho,hx,hv'⟩ := he
      exact ⟨W,ho.mem_nhds hx,fun σ hσ _ => sub_eq_zero.mp ((vanishes_iff _ _).mp hv' σ hσ)⟩
    · exact ⟨_,hk i x h,fun σ hσ he => (hσ (vertices n 0) he).elim⟩
  choose W hm hw' using hw
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, y ∈ W i := (Finset.eventually_all I).mpr (fun i _ => hm i)
  obtain ⟨S,hS,ho,hx⟩ := eventually_nhds_iff.mp (hI.and he)
  rw [← sub_eq_zero,← map_sub,germ_zero]
  refine ⟨S,ho,hx,(vanishes_iff _ _).mpr ?_⟩
  intro σ hσ
  have hs : k (start σ) ∈ I := (hS _ (hσ (vertices n 0))).1
  rw [LinearMap.sub_apply,sub_eq_zero]
  exact (assign_simplex _ _ σ).trans (hw' _ σ (fun z => (hS _ (hσ z)).2 _ hs) rfl)

theorem trivial_primitive {u : SC X K (n+1)} (hu : ∀ x, germ x K (n+1) u = 0)
    (hd : deriv u = 0) : ∃ v : SC X K n, (∀ x, germ x K n v = 0) ∧ deriv v = u := by
  let 𝒰 : Set (Set X) := {U | IsOpen U ∧ Lefschetz.Support.Vanishes u U}
  have h : Covers 𝒰 := by
    refine ⟨fun _ h => h.1,fun x => ?_⟩
    obtain ⟨U,hU,hx,e⟩ := (germ_zero _ _).mp (hu x)
    exact ⟨U,⟨hU,e⟩,hx⟩
  have he : Negligible 𝒰 u := by
    rintro σ ⟨U,hU,H⟩
    exact (vanishes_iff _ _).mp hU.2 σ H
  obtain ⟨v,hv,hd'⟩ := he.exact h hd
  refine ⟨v,fun x => ?_,hd'⟩
  obtain ⟨U,hU,hx⟩ := h.2 x
  exact (germ_zero _ _).mpr ⟨U,hU.1,hx,(vanishes_iff _ _).mpr fun σ H => hv σ ⟨U,hU,H⟩⟩

theorem trivial_class (c : cocycles (chains X) K n) (h : ∀ x, germ x K n c.val = 0) :
    cls c = 0 := by
  cases n with
  | zero =>
    have he : c = 0 := by
      apply Subtype.ext
      apply simplex_ext (P := Sing X)
      intro σ
      obtain ⟨U,_,hx,hu⟩ := (germ_zero _ _).mp (h (morph σ default))
      exact (vanishes_iff _ _).mp hu σ fun t =>
        (Subsingleton.elim (default : Domain 0) (ULift.up t)) ▸ hx
    rw [he,cls,map_zero]
  | succ n =>
    obtain ⟨v,_,hv⟩ := trivial_primitive h c.property
    exact (cls_zero c).mpr ⟨v,hv⟩

end Co

end Godement

end
end ConjectureE.GeometricCohomology
