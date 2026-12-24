import Mathlib.Tactic.Abel

/-! # Central extension of a group by a constant two-cocycle -/

namespace ConjectureE.BrauerGeometry.Trace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 520000
set_option maxRecDepth 3500

variable {G A : Type} [Group G] [AddCommGroup A]

structure Factor (G A : Type) [Group G] [AddCommGroup A] where
  c : G → G → A
  cycle : ∀ g h t, c h t + c g (h*t) = c g h + c (g*h) t

namespace Factor

variable (f : Factor G A)

theorem one_left (g : G) : f.c 1 g = f.c 1 1 := by
  have e := f.cycle 1 1 g
  rw [one_mul,one_mul] at e
  exact add_right_cancel e

theorem one_right (g : G) : f.c g 1 = f.c 1 1 := by
  have e := f.cycle g 1 1
  rw [one_mul,mul_one] at e
  exact add_right_cancel e.symm

/-- A section of this extension is exactly a primitive of the factor set. -/
@[ext]
structure Lift (f : Factor G A) where
  perm : G
  scalar : A

instance : Group (Lift f) where
  mul a b := ⟨a.perm * b.perm, a.scalar + b.scalar - f.c a.perm b.perm⟩
  mul_assoc a b d := by
    refine Lift.ext (mul_assoc _ _ _) ?_
    change a.scalar + b.scalar - f.c a.perm b.perm + d.scalar -
      f.c (a.perm * b.perm) d.perm =
      a.scalar + (b.scalar + d.scalar - f.c b.perm d.perm) -
      f.c a.perm (b.perm * d.perm)
    rw [show ∀ x y z u : A, x-y+z-u = x+z-(y+u) by intros; abel,
      ← f.cycle]
    abel
  one := ⟨1,f.c 1 1⟩
  one_mul a := by
    refine Lift.ext (one_mul _) ?_
    change f.c 1 1 + a.scalar - f.c 1 a.perm = _
    rw [f.one_left a.perm,add_sub_cancel_left]
  mul_one a := by
    refine Lift.ext (mul_one _) ?_
    change a.scalar + f.c 1 1 - f.c a.perm 1 = _
    rw [f.one_right a.perm,add_sub_cancel_right]
  inv a := ⟨a.perm⁻¹,f.c a.perm⁻¹ a.perm + f.c 1 1 - a.scalar⟩
  inv_mul_cancel a := by
    refine Lift.ext (inv_mul_cancel _) ?_
    change f.c a.perm⁻¹ a.perm + f.c 1 1 - a.scalar + a.scalar -
      f.c a.perm⁻¹ a.perm = f.c 1 1
    abel

def project : Lift f →* G where
  toFun := Lift.perm
  map_one' := rfl
  map_mul' _ _ := rfl

theorem project_surjective : Function.Surjective f.project :=
  fun p => ⟨⟨p,0⟩,rfl⟩

theorem commute (a b : Lift f) (h : Commute (f.project a) (f.project b))
    (e : f.c (f.project a) (f.project b) = f.c (f.project b) (f.project a)) :
    Commute a b := by
  refine Lift.ext h.eq ?_
  change a.scalar + b.scalar - f.c (f.project a) (f.project b) =
    b.scalar + a.scalar - f.c (f.project b) (f.project a)
  rw [e,add_comm]

theorem central (a b : Lift f) (h : f.project a = 1) : Commute a b :=
  f.commute _ _ (by rw [h];exact Commute.one_left _)
    (by rw [h,f.one_left _,f.one_right (f.project b)])

theorem primitive (s : G →* Lift f) (h : ∀ g, f.project (s g) = g) :
    ∃ b : G → A, ∀ g k, b g + b k - b (g*k) = f.c g k := by
  refine ⟨fun g => (s g).scalar, fun g k => ?_⟩
  dsimp only
  rw [map_mul]
  change (s g).scalar + (s k).scalar -
    ((s g).scalar + (s k).scalar - f.c (f.project (s g)) (f.project (s k))) = _
  rw [h,h,sub_sub_cancel]

end Factor

end
end ConjectureE.BrauerGeometry.Trace
