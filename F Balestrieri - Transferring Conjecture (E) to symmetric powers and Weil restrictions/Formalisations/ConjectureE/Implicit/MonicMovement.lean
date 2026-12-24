import ConjectureE.Implicit.DividedDifferences
import ConjectureE.Implicit.MarkedMovement

/-! # Movements from two unramified roots -/

open Polynomial
namespace ConjectureE.Implicit.Deformation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace PlaneRoot
variable {R A : Type} [CommRing R] [CommRing A]

variable {p : R[X][X]} {t s v w : R}

namespace Difference
variable (D : Difference p t s)

include D in
theorem vanishes : value t s p = 0 := by
  conv_lhs => rw [D.eqn]
  rw [_root_.map_sub,_root_.map_mul,_root_.map_mul,_root_.map_sub,value_X,value_C,eval_C,
    value_C,eval_sub,eval_X,eval_C,sub_self,sub_self,zero_mul,zero_mul,sub_zero]

def mark : Mark R (AdjoinRoot p) where
  ev := AdjoinRoot.lift (evalRingHom t) s D.vanishes
  comm := by
    apply RingHom.ext
    intro r
    change AdjoinRoot.lift (evalRingHom t) s D.vanishes (AdjoinRoot.of p (C r)) = r
    rw [AdjoinRoot.lift_of,coe_evalRingHom,eval_C]

theorem mark_t : D.mark.t = t := by
  change AdjoinRoot.lift (evalRingHom t) s D.vanishes (AdjoinRoot.of p X) = t
  rw [AdjoinRoot.lift_of,coe_evalRingHom,eval_X]

theorem mark_s (hm : p.Monic) : D.mark.s (AdjoinRoot.powerBasis' hm) = s :=
  AdjoinRoot.lift_root D.vanishes

theorem mark_mk (z : R[X][X]) : D.mark.ev (AdjoinRoot.mk p z) = value t s z :=
  AdjoinRoot.lift_mk D.vanishes _

def data (hm : p.Monic) : UnramifiedMark (AdjoinRoot.powerBasis' hm) D.mark where
  G := AdjoinRoot.mk p D.G
  H := AdjoinRoot.mk p D.H
  relation := by
    have e := congrArg (AdjoinRoot.mk p) D.eqn
    rw [AdjoinRoot.mk_self,_root_.map_sub,_root_.map_mul,_root_.map_mul,
      _root_.map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,AdjoinRoot.mk_C,_root_.map_sub] at e
    rw [Mark.M,Mark.L,line,D.mark_s,D.mark_t]
    exact sub_eq_zero.mp e.symm
  unit := (D.mark_mk D.G).symm ▸ D.unit

end Difference

def movement (hm : p.Monic) (D : Difference p t s) (E : Difference p v w)
    (hu : IsUnit (value v w D.G)) : Movement (AdjoinRoot.powerBasis' hm) where
  a := D.mark
  c := E.mark
  start := D.data hm
  finish := E.data hm
  w := (t-v) * (↑hu.unit⁻¹ : R)
  shift := by
    change D.mark.t - E.mark.t = _ * E.mark.ev (AdjoinRoot.mk p D.G)
    rw [D.mark_t,E.mark_t,E.mark_mk,mul_assoc,IsUnit.val_inv_mul,mul_one]
  unit := (E.mark_mk D.G).symm ▸ hu

theorem movement_zero (hm : p.Monic) (D : Difference p t s) (E : Difference p v w)
    (hu : IsUnit (value v w D.G)) (i : R →+* A) (h : i t = i v) :
    i (movement hm D E hu).w = 0 := by
  simp [movement,h]

end PlaneRoot

end
end ConjectureE.Implicit.Deformation
