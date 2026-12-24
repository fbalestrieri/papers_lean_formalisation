import ConjectureE.GeometricCohomology.GodementGroups

/-! # Connecting homomorphisms for the discontinuous section resolution -/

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

variable {A B C : System.{u} X} {A' B' C' : System.{v} Y}
    {f : Y → X} {g : Z → Y}

variable {i : Hom A B id} {p : Hom B C id}
    {i' : Hom A' B' id} {p' : Hom B' C' id}

namespace Exact
/-- A discontinuous lift has regular image in the quotient by regular sections,
and that image lies in the shifted kernel. -/
theorem lifts (h : Exact i p) (s : C.sections) :
    ∃ (v : A.shift.sections) (u : B.Raw), p.raw u = s.val ∧
      (i.shift continuous_id).global v = B.border u := by
  obtain ⟨u,hu⟩ := Hom.raw_surj h.surj s.val
  have he : (p.shift continuous_id).global (B.border u) = 0 := by
    rw [Hom.border_comm,hu,border_zero]
    exact s.property
  obtain ⟨v,hv⟩ := (h.shift.global _).mp he
  exact ⟨v,u,hu,hv⟩

/-- Two lifts differ by a coboundary. -/
theorem unique (h : Exact i p) {s t : A.shift.sections} {u v : B.Raw}
    (hu : p.raw u = p.raw v) (hs : (i.shift continuous_id).global s = B.border u)
    (ht : (i.shift continuous_id).global t = B.border v) :
    ∃ w, A.border w = s-t := by
  obtain ⟨w,hw⟩ := (h.raw (u-v)).mp (by rw [map_sub,hu,sub_self])
  refine ⟨w,Hom.global_inj h.shift.inj ?_⟩
  rw [Hom.border_comm,hw,map_sub,map_sub,hs,ht]

variable (h : Exact i p) (n : ℕ)

def representative (s : (C.iter n).sections) : (A.iter (n+1)).sections :=
  ((h.iter n).lifts s).choose

theorem representative_lift (s : (C.iter n).sections) :
    ∃ u, (p.iter continuous_id n).raw u = s.val ∧
      (i.iter continuous_id (n+1)).global (h.representative n s) = (B.iter n).border u :=
  ((h.iter n).lifts s).choose_spec

theorem compute (s : (C.iter n).sections) {u : (B.iter n).Raw} {v : (A.iter (n+1)).sections}
    (hu : (p.iter continuous_id n).raw u = s.val)
    (hv : (i.iter continuous_id (n+1)).global v = (B.iter n).border u) :
    A.cls (n+1) (h.representative n s) = A.cls (n+1) v := by
  obtain ⟨w,hw,he⟩ := h.representative_lift n s
  rw [← sub_eq_zero,← map_sub,cls_zero_succ]
  exact (h.iter n).unique (hw.trans hu.symm) he hv

def onSections : (C.iter n).sections →+ A.H (n+1) :=
  AddMonoidHom.mk' (fun s => A.cls (n+1) (h.representative n s)) (by
    intro s t
    obtain ⟨u,hu,he⟩ := h.representative_lift n s
    obtain ⟨v,hv,hf⟩ := h.representative_lift n t
    rw [← map_add]
    apply h.compute n (u := u+v)
    · rw [map_add,hu,hv]
      rfl
    · rw [map_add,he,hf,map_add])

theorem sections_zero (s : (C.iter n).sections) (hs : s ∈ C.boundaries n) :
    h.onSections n s = 0 := by
  cases n with
  | zero =>
    change s = 0 at hs
    rw [hs,map_zero]
  | succ n =>
    obtain ⟨t,rfl⟩ := hs
    obtain ⟨u,rfl⟩ := Hom.raw_surj (h.iter n).surj t
    refine (h.compute (n+1) _ (u := ((B.iter n).border u).val) (v := 0) rfl ?_).trans
      (map_zero _)
    rw [map_zero,eq_comm,border_zero]
    exact ((B.iter n).border u).property

/-- Connecting map in any degree, without choosing additive splittings on stalks. -/
def delta : C.H n →+ A.H (n+1) :=
  QuotientAddGroup.lift _ (h.onSections n) (fun s hs => h.sections_zero n s hs)

theorem delta_cls (s : (C.iter n).sections) :
    h.delta n (C.cls n s) = A.cls (n+1) (h.representative n s) := rfl

theorem delta_lift (s : (C.iter n).sections) {u : (B.iter n).Raw} {v : (A.iter (n+1)).sections}
    (hu : (p.iter continuous_id n).raw u = s.val)
    (hv : (i.iter continuous_id (n+1)).global v = (B.iter n).border u) :
    h.delta n (C.cls n s) = A.cls (n+1) v :=
  h.compute n s hu hv

end Exact

end System

end Godement

end
end ConjectureE.GeometricCohomology
