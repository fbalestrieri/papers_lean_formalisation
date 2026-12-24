import ConjectureE.ComparisonTheory.TransferFibre

/-! # Transfer of a Godement system through a finite closed map -/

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

/-- A trace on arbitrary families of germs, local over each fibre, which
sends simultaneous sections near the fibre to sections near the base point. -/
structure Trace (π : X → Y) (A : System.{u} X) (B : System.{v} Y) where
  raw : A.Raw →+ B.Raw
  fibre (y : Y) (s t : A.Raw) : (∀ x, π x = y → s x = t x) → raw s y = raw t y
  reg (y : Y) (s : A.Raw) : (∀ x, π x = y → s ∈ A.regular x) → raw s ∈ B.regular y

namespace Trace

variable [T2Space X] (h : FiniteMap π) (F : Trace π A B)

def evalShift (s : A.shift.Raw) (y : Y) : B.shift.G y :=
  B.residue y (F.raw (h.representatives y s))

theorem evalShift_eq (s : A.shift.Raw) (y : Y) (t : A.Raw)
    (ht : ∀ x, π x = y → A.residue x t = s x) :
    evalShift h F s y = B.residue y (F.raw t) := by
  change B.residue y (F.raw _) = _
  rw [← sub_eq_zero,← map_sub,← map_sub,residue_zero]
  apply F.reg
  intro x hx
  rw [← residue_zero,map_sub,h.representatives_apply y s x hx,ht x hx,sub_self]

theorem evalShift_add (s t : A.shift.Raw) (y : Y) :
    evalShift h F (s+t) y = evalShift h F s y + evalShift h F t y := by
  have he (x : X) (hx : π x = y) :
      A.residue x (h.representatives y s + h.representatives y t) = (s+t) x := by
    rw [map_add,h.representatives_apply y s x hx,h.representatives_apply y t x hx]
    rfl
  rw [evalShift_eq h F _ y _ he,map_add,map_add]
  rfl

def shift : Trace π A.shift B.shift where
  raw := AddMonoidHom.mk' (evalShift h F) (fun s t => funext (evalShift_add h F s t))
  fibre y s t he := evalShift_eq h F s y (h.representatives y t)
    (fun x hx => (h.representatives_apply y t x hx).trans (he x hx).symm)
  reg := by
    intro y s hs
    obtain ⟨t,ht⟩ := h.nearby y s hs
    refine ⟨F.raw t,?_⟩
    filter_upwards [ht] with z hz using (evalShift_eq h F s z t hz).symm

def global (F : Trace π A B) : A.sections →+ B.sections :=
  (F.raw.comp A.sections.subtype).codRestrict B.sections
    (fun s y => F.reg y s.val (fun x _ => s.property x))

theorem border_comm (t : A.Raw) :
    (shift h F).global (A.border t) = B.border (F.raw t) :=
  Subtype.ext (funext fun y => evalShift_eq h F _ y t (fun _ _ => rfl))

def iter : (n : ℕ) → Trace π (A.iter n) (B.iter n)
  | 0 => F
  | n+1 => shift h (iter n)

def map (n : ℕ) : A.H n →+ B.H n :=
  QuotientAddGroup.map _ _ (iter h F n).global (by
    cases n with
    | zero => exact bot_le
    | succ n =>
      rintro s ⟨t,rfl⟩
      exact ⟨(iter h F n).raw t,(border_comm h (iter h F n) t).symm⟩)

theorem map_cls (n : ℕ) (s : (A.iter n).sections) :
    map h F n (A.cls n s) = B.cls n ((iter h F n).global s) := rfl

end Trace

end System

end Godement
end
end ConjectureE.GeometricCohomology
