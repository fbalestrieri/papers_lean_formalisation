import ConjectureE.GeometricCohomology.DeRham.Map

/-! # Correcting singular cycles by locally zero cochains -/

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

abbrev Cycle (X : TopCat.{0}) (n : ℕ) := cocycles (chains X) ℝ n

theorem trivial_primitive {u : SC X ℝ (n+1)} (hu : Zero (A := cochains X (n+1)) u)
    (hd : deriv u = 0) : ∃ v : SC X ℝ n, Zero (A := cochains X n) v ∧ deriv v = u := by
  let 𝒰 : Set (Set X) := {U | IsOpen U ∧ Vanishes u U}
  have h : Covers 𝒰 := by
    refine ⟨fun _ h => h.1,fun x => ?_⟩
    obtain ⟨U,hU,hx,e⟩ := outside.mp (hu x)
    exact ⟨U,⟨hU,e⟩,hx⟩
  have he : Negligible 𝒰 u := by
    rintro σ ⟨U,hU,H⟩
    exact (vanishes_iff _ _).mp hU.2 σ H
  obtain ⟨v,hv,hd'⟩ := he.exact h hd
  refine ⟨v,fun x => ?_,hd'⟩
  obtain ⟨U,hU,hx⟩ := h.2 x
  exact outside.mpr ⟨U,hU.1,hx,(vanishes_iff _ _).mpr fun σ H => hv σ ⟨U,hU,H⟩⟩

theorem correct {u : SC X ℝ n} (hu : Zero (A := cochains X (n+1)) (deriv u)) :
    ∃ c : Cycle X n, ∀ x, At (A := cochains X n) x u c.val := by
  obtain ⟨v,hv,he⟩ := trivial_primitive hu (Cohomology.d_d u _ _)
  have hc : deriv (u-v) = 0 := by
    rw [Subdivision.deriv,map_sub]
    exact sub_eq_zero.mpr he.symm
  refine ⟨⟨u-v,hc⟩,fun x => ?_⟩
  change u - (u-v) ∈ (cochains X n).van x
  rw [sub_sub_cancel]
  exact hv x

theorem trivial_class (c : Cycle X n) (h : Zero (A := cochains X n) c.val) :
    cls c = 0 := by
  cases n with
  | zero =>
    have he : c = 0 := by
      apply Subtype.ext
      apply simplex_ext (P := Sing X)
      intro σ
      obtain ⟨U,_,hx,hu⟩ := outside.mp (h (morph σ default))
      exact (vanishes_iff _ _).mp hu σ fun t =>
        (Subsingleton.elim (default : Domain 0) (ULift.up t)) ▸ hx
    rw [he,cls,map_zero]
  | succ n =>
    obtain ⟨v,_,hv⟩ := trivial_primitive h c.property
    exact (cls_zero c).mpr ⟨v,hv⟩

theorem cls_of_at {c b : Cycle X n}
    (h : ∀ x, At (A := cochains X n) x c.val b.val) : cls c = cls b := by
  have he := trivial_class (c-b) h
  rw [cls,map_sub] at he
  exact sub_eq_zero.mp he

theorem cls_boundary [CompactSpace X] [T2Space X] (h : LocallyContractibleSpace X)
    (c : Cycle X n) : cls c = 0 ↔ (singular h).Boundary n c.val := by
  cases n with
  | zero =>
    refine ⟨fun hc => ?_,trivial_class c⟩
    obtain ⟨v,hv⟩ := (cls_zero c).mp hc
    have hz : c.val = 0 := hv.symm.trans (zero_d _ v)
    rw [hz]
    exact fun _ => Submodule.zero_mem _
  | succ n =>
    constructor
    · intro hc
      obtain ⟨v,hv⟩ := (cls_zero c).mp hc
      refine ⟨v,fun x => ?_⟩
      change SC X ℝ n at v
      change c.val - deriv v ∈ (cochains X (n+1)).van x
      rw [show deriv v = c.val from hv,sub_self]
      exact Submodule.zero_mem _
    rintro ⟨v,hv⟩
    exact (cls_of_at (c := c) (b := intoCycles (chains X) ℝ (n+1) v) hv).trans
      ((cls_zero _).mpr ⟨v,rfl⟩)

end Local
end DeRham

end
end ConjectureE.GeometricCohomology
