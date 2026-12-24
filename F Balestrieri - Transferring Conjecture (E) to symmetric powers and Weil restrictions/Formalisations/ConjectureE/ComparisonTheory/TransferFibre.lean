import ConjectureE.ComparisonTheory.GodementLocal

/-! # Simultaneous local representatives over a finite fibre -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

universe u v w
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace System

variable {A : System.{u} X} {B : System.{v} Y} {C : System.{w} Z} {π : X → Y}

theorem patch [T2Space X] {s : Set X} (hs : s.Finite)
    (u : ∀ x ∈ s, A.Raw) :
    ∃ t : A.Raw, ∀ x (hx : x ∈ s), ∀ᶠ z in 𝓝 x, t z = u x hx z := by
  classical
  obtain ⟨U,hU,hd⟩ := hs.t2_separation
  let t (z : X) : A.G z :=
    if h : ∃ x ∈ s, z ∈ U x then u h.choose h.choose_spec.1 z else 0
  refine ⟨t,fun x hx => ?_⟩
  filter_upwards [(hU x).2.mem_nhds (hU x).1] with z hz
  have H : ∃ x ∈ s, z ∈ U x := ⟨x,hx,hz⟩
  have he : H.choose = x := by
    by_contra hn
    exact Set.disjoint_left.mp (hd H.choose_spec.1 hx hn) H.choose_spec.2 hz
  unfold t
  rw [dif_pos H]
  exact congrArg (fun y : s => u y.val y.property z) (show (⟨H.choose,H.choose_spec.1⟩ : s) = ⟨x,hx⟩ from Subtype.ext he)

structure FiniteMap (π : X → Y) : Prop where
  continuous : Continuous π
  closed : IsClosedMap π
  finite (y : Y) : (π ⁻¹' {y}).Finite

variable [T2Space X] (h : FiniteMap π)

def FiniteMap.representatives (h : FiniteMap π) (y : Y) (s : A.shift.Raw) : A.Raw :=
  (patch (A := A) (h.finite y) (fun x _ => (A.residue_surjective x (s x)).choose)).choose

theorem FiniteMap.representatives_apply (y : Y) (s : A.shift.Raw) (x : X) (hx : π x = y) :
    A.residue x (h.representatives y s) = s x := by
  let u := fun z : X => (A.residue_surjective z (s z)).choose
  have he : ∀ᶠ z in 𝓝 x, h.representatives y s z = u x z :=
    (patch (A := A) (h.finite y) (fun z _ => u z)).choose_spec x hx
  have hu : A.residue x (u x) = s x := (A.residue_surjective x (s x)).choose_spec
  rw [← hu,← sub_eq_zero,← map_sub,residue_zero]
  apply A.local_mem x (A.regular x).zero_mem
  filter_upwards [he] with z hz using (sub_eq_zero.mpr hz).symm

include h in
theorem FiniteMap.nearby (y : Y) (s : A.shift.Raw)
    (hs : ∀ x, π x = y → s ∈ A.shift.regular x) :
    ∃ t : A.Raw, ∀ᶠ z in 𝓝 y, ∀ x, π x = z → A.residue x t = s x := by
  have H (x) (hx : x ∈ π ⁻¹' {y}) :
      ∃ t : A.Raw, ∀ᶠ z in 𝓝 x, A.residue z t = s z := hs x hx
  choose u hu using H
  obtain ⟨t,ht⟩ := patch (A := A) (h.finite y) u
  refine ⟨t,h.closed.eventually_nhds_fiber (p := fun x => A.residue x t = s x) y ?_⟩
  intro x hx
  filter_upwards [hu x hx,eventually_eventually_nhds.mpr (ht x hx)] with z hz he
  rw [← hz,← sub_eq_zero,← map_sub,residue_zero]
  apply A.local_mem z (A.regular z).zero_mem
  filter_upwards [he] with b hb using (sub_eq_zero.mpr hb).symm

end System

end Godement
end
end ConjectureE.GeometricCohomology
