import ConjectureE.Implicit.PlaneMarks

/-! # Equations for moving a marked point -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
namespace Deformation
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R[X] S] (b : PowerBasis R[X] S)

structure Movement where
  a : Mark R S
  c : Mark R S
  start : UnramifiedMark b a
  finish : UnramifiedMark b c
  w : R
  shift : a.t - c.t = w * c.ev start.G
  unit : IsUnit (c.ev start.G)

namespace Movement
variable {b} (P : Movement b)

def B := target P.a.t P.w P.start.G
def D := P.a.M b + scalar S P.w * P.start.H
def W (z : S) := 1 + scalar S P.w * z

theorem first : P.a.M b * P.B = P.a.L * P.D := by
  change _ * (P.a.L + scalar S P.w * P.start.G) =
    P.a.L * (P.a.M b + scalar S P.w * P.start.H)
  rw [mul_add,mul_add,mul_left_comm _ (scalar S P.w),P.start.relation]
  ring

theorem ev_B : P.c.ev P.B = 0 := by
  rw [B,target,line,map_add,map_mul,map_sub,Mark.scalar_ev,Mark.scalar_ev]
  change P.c.t - P.a.t + P.w * _ = 0
  rw [← P.shift]
  ring

theorem ev_D : P.c.ev P.D = 0 := by
  apply P.unit.mul_left_cancel
  have h := congrArg P.c.ev P.start.relation
  rw [map_mul,map_mul,Mark.L,line,map_sub,Mark.scalar_ev] at h
  change _ = (P.c.t - P.a.t) * _ at h
  rw [D,map_add,map_mul,Mark.scalar_ev,mul_add,mul_comm _ (P.c.ev (P.a.M b)),h,mul_zero,
    ← mul_assoc,mul_comm _ P.w,← P.shift]
  ring

theorem none {F : Type} [Field F] (a : R →+* F) (h : a P.w = 0) :
    a.comp P.c.ev = a.comp P.a.ev := by
  have hl := congrArg a P.ev_B
  rw [B,target,map_add,map_mul,Mark.scalar_ev,map_add,map_mul,h,zero_mul,add_zero,map_zero] at hl
  have hm := congrArg a P.ev_D
  rw [D,map_add,map_mul,Mark.scalar_ev,map_add,map_mul,h,zero_mul,add_zero,map_zero] at hm
  have H := P.a.unique b (a.comp P.c.ev) hl hm
  rw [RingHom.comp_assoc (scalar S) P.c.ev a,P.c.comm,RingHom.comp_id] at H
  exact H

def Good (z : S) := P.W z * P.c.L ∈ Ideal.span {P.B,P.D} ∧
  P.W z * P.c.M b ∈ Ideal.span {P.B,P.D}

theorem determinant : ∃ z, P.Good z := by
  obtain ⟨r,s,e⟩ := P.c.difference b P.start.G
  obtain ⟨v,u,h⟩ := P.c.difference b P.start.H
  let w := scalar S P.w
  have eb : P.B = (1+w*r)*P.c.L + (w*s)*P.c.M b := by
    have H := congrArg (scalar S (R := R)) P.shift
    rw [map_sub,map_mul] at H
    change P.a.L + w * P.start.G = _
    rw [e,Mark.L,Mark.L,line,line]
    unfold w
    linear_combination -H
  have ed : P.D = (w*v)*P.c.L + (1+w*u)*P.c.M b := by
    have H := P.ev_D
    rw [D,map_add,map_mul,Mark.scalar_ev,Mark.M,map_sub,Mark.scalar_ev] at H
    have H' := congrArg (scalar S (R := R)) H
    rw [map_add,map_sub,map_mul,map_zero] at H'
    change P.a.M b + w * P.start.H = _
    rw [h,Mark.M,Mark.M]
    unfold Mark.s w
    unfold Mark.s at H'
    linear_combination H'
  refine ⟨r+u+w*(r*u-s*v),?_,?_⟩
  · apply Ideal.mem_span_pair.mpr
    refine ⟨1+w*u,-w*s,?_⟩
    rw [eb,ed,W]
    unfold w
    ring
  apply Ideal.mem_span_pair.mpr
  refine ⟨-w*v,1+w*r,?_⟩
  rw [eb,ed,W]
  unfold w
  ring

end Movement

end Deformation
end
end ConjectureE.Implicit
