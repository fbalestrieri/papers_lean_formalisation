import ConjectureE.ComparisonTheory.GodementFine

/-! # Dimension shifting for fine resolutions -/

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
theorem Hom.global_surj {F : Hom A B id} (h : ∀ x, Function.Bijective (F.app x)) :
    Function.Surjective F.global := by
  intro t
  obtain ⟨s,hs⟩ := Hom.raw_surj (fun x => (h x).surjective) t.val
  have he : s ∈ A.sections := fun x => Hom.reflect (fun x => (h x).injective) x (hs.symm ▸ t.property x)
  exact ⟨⟨s,he⟩,Subtype.ext hs⟩

theorem Hom.map_bijective {F : Hom A B id} (h : ∀ x, Function.Bijective (F.app x)) (n : ℕ) :
    Function.Bijective (F.map continuous_id n) := by
  have hi (m : ℕ) (x : X) : Function.Bijective ((F.iter continuous_id m).app x) := by
    induction m generalizing x with
    | zero => exact h x
    | succ m ih => exact ⟨Hom.shift_inj (fun x => (ih x).injective) x,
        Hom.shift_surj (fun x => (ih x).surjective) x⟩
  constructor
  · intro s t e
    rw [← sub_eq_zero,← map_sub] at e
    apply sub_eq_zero.mp
    generalize s-t = u at *
    obtain ⟨v,rfl⟩ := A.cls_surj n u
    rw [Hom.map_cls] at e
    cases n with
    | zero =>
      rw [cls_zero_zero] at e ⊢
      exact Hom.global_inj (fun x => (h x).injective) (e.trans (map_zero F.global).symm)
    | succ n =>
      rw [cls_zero_succ] at e ⊢
      obtain ⟨w,hw⟩ := e
      obtain ⟨z,rfl⟩ := Hom.raw_surj (fun x => (hi n x).surjective) w
      exact ⟨z,Hom.global_inj (fun x => (hi (n+1) x).injective) hw⟩
  · intro t
    obtain ⟨v,rfl⟩ := B.cls_surj n t
    obtain ⟨s,rfl⟩ := Hom.global_surj (hi n) v
    exact ⟨A.cls n s,rfl⟩

variable {i : Hom A B id} {p : Hom B C id}

theorem Exact.delta_surj (h : Exact i p) (hf : B.Fine) (n : ℕ) :
    Function.Surjective (h.delta n) :=
  fun x => (h.delta_image n x).mp (hf.zero n _)

theorem Exact.delta_inj (h : Exact i p) (hf : B.Fine) (n : ℕ) :
    Function.Injective (h.delta (n+1)) := by
  intro s t e
  rw [← sub_eq_zero,← map_sub,h.delta_kernel] at e
  obtain ⟨v,hv⟩ := e
  rw [hf.zero n v,map_zero] at hv
  exact sub_eq_zero.mp hv.symm

theorem Exact.delta_exact (h : Exact i p) (s : C.sections) :
    h.delta 0 (C.cls 0 s) = 0 ↔ ∃ t, p.global t = s := by
  rw [h.delta_kernel]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨t,rfl⟩ := B.cls_surj _ u
    rw [Hom.map_cls,← sub_eq_zero,← map_sub,cls_zero_zero,sub_eq_zero] at hu
    exact ⟨t,hu⟩
  · rintro ⟨t,rfl⟩
    exact ⟨B.cls 0 t,rfl⟩

end System

end Godement

end
end ConjectureE.GeometricCohomology
