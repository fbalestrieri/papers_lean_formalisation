import Mathlib.RingTheory.Etale.StandardEtale

/-! # Divided differences for marked monic equations -/

open Polynomial
namespace ConjectureE.Implicit.Deformation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace PlaneRoot
variable {R A : Type} [CommRing R] [CommRing A]

def value (t s : R) := eval₂RingHom (evalRingHom t) s

theorem value_X (t s : R) : value t s X = s := eval₂_X _ _

theorem value_C (t s : R) (p : R[X]) : value t s (C p) = eval t p := eval₂_C _ _

theorem value_map (t s : R) (p : R[X][X]) (f : R →+* A) :
    value (f t) (f s) (p.map (mapRingHom f)) = f (value t s p) := by
  have he : (evalRingHom (f t)).comp (mapRingHom f) = f.comp (evalRingHom t) := by
    apply RingHom.ext
    intro z
    change eval (f t) (z.map f) = f (eval t z)
    rw [eval_map,eval₂_at_apply]
  rw [value,value,coe_eval₂RingHom,coe_eval₂RingHom,eval₂_map,he,hom_eval₂]

structure Difference (p : R[X][X]) (t s : R) where
  G : R[X][X]
  H : R[X][X]
  eqn : p = (X-C (C s))*G - C (X-C t)*H
  unit : IsUnit (value t s G)

theorem difference (p : R[X][X]) (t s : R) (h : value t s p = 0)
    (hu : IsUnit (value t s (derivative p))) : Nonempty (Difference p t s) := by
  obtain ⟨G,hG⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := C s)
  have he : IsRoot (eval (C s) p) t := by
    change evalRingHom t (eval (C s) p) = 0
    rw [← eval₂_at_apply,coe_evalRingHom,eval_C]
    exact h
  obtain ⟨H,hH⟩ := dvd_iff_isRoot.mpr he
  refine ⟨⟨G,-C H,?_,?_⟩⟩
  · rw [← hG,hH,map_mul]
    ring
  have hd := congrArg derivative hG
  rw [map_sub,derivative_C,sub_zero,derivative_mul,derivative_X_sub_C,one_mul] at hd
  rw [hd,map_add,map_mul,map_sub,value_X,value_C,eval_C,sub_self,zero_mul,add_zero] at hu
  exact hu

namespace Difference
variable {p : R[X][X]} {t s : R} (D : Difference p t s)

def map (f : R →+* A) : Difference (p.map (mapRingHom f)) (f t) (f s) where
  G := D.G.map (mapRingHom f)
  H := D.H.map (mapRingHom f)
  eqn := by
    conv_lhs => rw [D.eqn]
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_sub,map_X,map_C,map_C]
    simp
  unit := by
    rw [value_map]
    exact D.unit.map f

theorem mapped_value (f : R →+* A) (v w : R) :
    value (f v) (f w) (D.map f).G = f (value v w D.G) := value_map ..

end Difference

end PlaneRoot

end
end ConjectureE.Implicit.Deformation
