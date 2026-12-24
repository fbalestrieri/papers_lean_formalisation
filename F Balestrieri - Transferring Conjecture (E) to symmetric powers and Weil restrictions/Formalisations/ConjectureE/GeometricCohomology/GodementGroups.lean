import ConjectureE.GeometricCohomology.GodementExact

/-! # Functorial Godement cohomology -/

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
/-- Iterated cokernel, the sheaf of cycles in resolution degree `n`. -/
def iter (A : System X) : ℕ → System X
  | 0 => A
  | n+1 => (A.iter n).shift

def Hom.iter (F : Hom A A' f) (hf : Continuous f) :
    (n : ℕ) → Hom (A.iter n) (A'.iter n) f
  | 0 => F
  | n+1 => (F.iter hf n).shift hf

theorem Hom.iter_identity (A : System X) (n : ℕ) :
    (identity A).iter continuous_id n = identity (A.iter n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Hom.iter,ih,shift_identity]
    rfl

theorem Hom.iter_then {D : System.{w} Z}
    (F : Hom A A' f) (G : Hom A' D g) (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    (F.thenMap G).iter (hf.comp hg) n = (F.iter hf n).thenMap (G.iter hg n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Hom.iter,ih,shift_then]
    rfl

theorem Exact.iter {i : Hom A B id} {p : Hom B C id} (h : Exact i p) (n : ℕ) :
    Exact (i.iter continuous_id n) (p.iter continuous_id n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.shift

def boundaries (A : System X) : (n : ℕ) → AddSubgroup (A.iter n).sections
  | 0 => ⊥
  | n+1 => (A.iter n).border.range

abbrev H (A : System X) (n : ℕ) := (A.iter n).sections ⧸ A.boundaries n

abbrev cls (A : System X) (n : ℕ) : (A.iter n).sections →+ A.H n :=
  QuotientAddGroup.mk' _

theorem cls_surj (A : System X) (n : ℕ) : Function.Surjective (A.cls n) :=
  QuotientAddGroup.mk'_surjective _

theorem cls_zero (A : System X) (n : ℕ) (s : (A.iter n).sections) :
    A.cls n s = 0 ↔ s ∈ A.boundaries n :=
  QuotientAddGroup.eq_zero_iff s

theorem cls_zero_succ (A : System X) (n : ℕ) (s : (A.iter (n+1)).sections) :
    A.cls (n+1) s = 0 ↔ ∃ t, (A.iter n).border t = s := A.cls_zero (n+1) s

theorem cls_zero_zero (A : System X) (s : A.sections) : A.cls 0 s = 0 ↔ s = 0 :=
  A.cls_zero 0 s

def Hom.map (F : Hom A A' f) (hf : Continuous f) (n : ℕ) : A.H n →+ A'.H n :=
  QuotientAddGroup.map _ _ (F.iter hf n).global (by
    cases n with
    | zero => exact bot_le
    | succ n =>
      rintro s ⟨t,rfl⟩
      exact ⟨(F.iter hf n).raw t,rfl⟩)

theorem Hom.map_cls (F : Hom A A' f) (hf : Continuous f) (n : ℕ) (s : (A.iter n).sections) :
    F.map hf n (A.cls n s) = A'.cls n ((F.iter hf n).global s) := rfl

theorem Hom.map_then {D : System.{w} Z}
    (F : Hom A A' f) (G : Hom A' D g) (hf : Continuous f) (hg : Continuous g) (n : ℕ)
    (t : A.H n) :
    (F.thenMap G).map (hf.comp hg) n t = G.map hg n (F.map hf n t) := by
  obtain ⟨s,rfl⟩ := A.cls_surj n t
  rw [map_cls,iter_then,map_cls,map_cls]
  rfl

end System

end Godement

end
end ConjectureE.GeometricCohomology
