import ConjectureE.GeometricCohomology.GodementDelta

/-! # Exactness and naturality in Godement cohomology -/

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
variable (h : Exact i p) (n : ℕ)

theorem delta_zero (t : B.H n) : h.delta n (p.map continuous_id n t) = 0 := by
  obtain ⟨s,rfl⟩ := B.cls_surj n t
  rw [Hom.map_cls]
  refine (h.delta_lift n _ (u := s.val) (v := 0) rfl ?_).trans (map_zero _)
  rw [map_zero,eq_comm,border_zero]
  exact s.property

theorem delta_kernel (x : C.H n) :
    h.delta n x = 0 ↔ ∃ t, p.map continuous_id n t = x := by
  refine ⟨?_,fun ⟨t,ht⟩ => ht ▸ h.delta_zero n t⟩
  obtain ⟨s,rfl⟩ := C.cls_surj n x
  rw [delta_cls,cls_zero_succ]
  rintro ⟨v,hv⟩
  obtain ⟨u,hu,he⟩ := h.representative_lift n s
  rw [← hv] at he
  have hw : u - (i.iter continuous_id n).raw v ∈ (B.iter n).sections := by
    rw [← border_zero,map_sub,sub_eq_zero]
    exact he.symm
  refine ⟨B.cls n ⟨_,hw⟩,?_⟩
  rw [Hom.map_cls]
  apply congrArg (C.cls n)
  apply Subtype.ext
  change (p.iter continuous_id n).raw (u - (i.iter continuous_id n).raw v) = s.val
  rw [map_sub,(h.iter n).zero,sub_zero,hu]

theorem delta_image (x : A.H (n+1)) :
    i.map continuous_id (n+1) x = 0 ↔ ∃ y, h.delta n y = x := by
  constructor
  · obtain ⟨s,rfl⟩ := A.cls_surj _ x
    rw [Hom.map_cls,cls_zero_succ]
    rintro ⟨u,hu⟩
    have hu' : (p.iter continuous_id n).raw u ∈ (C.iter n).sections := by
      rw [← border_zero,← Hom.border_comm _ continuous_id,hu]
      exact ((h.iter (n+1)).global _).mpr ⟨s,rfl⟩
    exact ⟨C.cls n ⟨_,hu'⟩,h.delta_lift n _ rfl hu.symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨s,rfl⟩ := C.cls_surj _ y
    obtain ⟨u,-,hu⟩ := h.representative_lift n s
    rw [delta_cls,Hom.map_cls,cls_zero_succ]
    exact ⟨u,hu.symm⟩

theorem natural (h' : Exact i' p') (F : Hom A A' f) (G : Hom B B' f) (L : Hom C C' f)
    (hf : Continuous f) (hi : i.thenMap G = F.thenMap i') (hp : p.thenMap L = G.thenMap p')
    (x : C.H n) : h'.delta n (L.map hf n x) = F.map hf (n+1) (h.delta n x) := by
  have Q (m : ℕ) :
      (i.iter continuous_id m).thenMap (G.iter hf m) = (F.iter hf m).thenMap (i'.iter continuous_id m) := by
    rw [← Hom.iter_then,← Hom.iter_then]
    exact congrArg (fun J : Hom A B' f => J.iter hf m) hi
  have P (m : ℕ) :
      (p.iter continuous_id m).thenMap (L.iter hf m) = (G.iter hf m).thenMap (p'.iter continuous_id m) := by
    rw [← Hom.iter_then,← Hom.iter_then]
    exact congrArg (fun J : Hom B C' f => J.iter hf m) hp
  obtain ⟨s,rfl⟩ := C.cls_surj _ x
  obtain ⟨u,hu,he⟩ := h.representative_lift n s
  rw [Hom.map_cls,h.delta_cls,Hom.map_cls]
  apply h'.delta_lift n _ (u := (G.iter hf n).raw u)
  · change ((G.iter hf n).thenMap (p'.iter continuous_id n)).raw u = (L.iter hf n).raw s.val
    rw [← P n,← hu]
    rfl
  · change ((F.iter hf (n+1)).thenMap (i'.iter continuous_id (n+1))).global _ = _
    rw [← Q (n+1)]
    change (G.iter hf (n+1)).global ((i.iter continuous_id (n+1)).global _) = _
    rw [he]
    rfl

end Exact

end System

end Godement

end
end ConjectureE.GeometricCohomology
