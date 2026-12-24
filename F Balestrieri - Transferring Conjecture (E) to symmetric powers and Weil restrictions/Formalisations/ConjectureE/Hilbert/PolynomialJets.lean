import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div

/-! # Finite polynomial approximations to a simple root -/

open Polynomial
namespace ConjectureE.Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R S : Type} [CommRing R] [CommRing S]

/-- The first coordinate is the parameter, the second is the unknown. -/
def fibre (F : R[X][X]) (x : R) : R[X] := F.map (evalRingHom x)

theorem fibre_eval (F : R[X][X]) (u : R[X]) (x : R) :
    eval (eval x u) (fibre F x) = eval x (eval u F) :=
  eval_map_apply (evalRingHom x) u

theorem fibre_derivative (F : R[X][X]) (x : R) :
    (fibre F x).derivative = fibre F.derivative x :=
  derivative_map _ _

theorem fibre_map (F : R[X][X]) (f : R →+* S) (x : R) :
    fibre (F.map (mapRingHom f)) (f x) = (fibre F x).map f := by
  rw [fibre,fibre,map_map,map_map]
  exact congrArg (fun h => F.map h) (RingHom.ext fun p => eval_map_apply f x)

structure Jet (F : R[X][X]) (r : R) (d : ℕ) (u : R[X]) : Prop where
  center : eval 0 u = r
  degree : u.natDegree ≤ d
  order : X ^ (d+1) ∣ eval u F

theorem Jet.map {F : R[X][X]} {u : R[X]} {r : R} {d : ℕ} (h : Jet F r d u)
    (f : R →+* S) : Jet (F.map (mapRingHom f)) (f r) d (u.map f) := by
  refine ⟨?_,natDegree_map_le.trans h.degree,?_⟩
  · rw [← h.center,← eval_map_apply f 0,_root_.map_zero]
  have H := map_dvd (mapRingHom f) h.order
  rw [← eval_map_apply (mapRingHom f),_root_.map_pow,show mapRingHom f X = X from map_X f] at H
  exact H

variable [Nontrivial R]

/-- Lift the simple root by one coefficient at each stage. The
coefficient ring itself may have polynomial parameters. -/
theorem jets (F : R[X][X]) (r : R) (hr : eval r (fibre F 0) = 0)
    (hs : IsUnit (eval r (fibre F 0).derivative)) (d : ℕ) :
    ∃ u, Jet F r d u := by
  induction d with
  | zero =>
    refine ⟨C r,eval_C ..,by simp,?_⟩
    rw [zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,← fibre_eval,eval_C,hr]
  | succ d ih =>
    obtain ⟨u,hu,hd,q,hq⟩ := ih
    obtain ⟨a,ha⟩ := hs.exists_right_inv
    let b := -(a * eval 0 q)
    let w : R[X] := C b * X ^ (d+1)
    have hw : w.natDegree ≤ d+1 :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le
    have hz : eval 0 w = 0 := by simp [w]
    refine ⟨u+w,by rw [eval_add,hu,hz,add_zero],
      (natDegree_add_le _ _).trans (max_le (hd.trans (Nat.le_succ _)) hw),?_⟩
    obtain ⟨c,hc⟩ := F.exists_mul_sq_add_linear_part_eq_eval_add u w
    let v := c * w * C b + eval u F.derivative * C b + q
    have hv : X ∣ v := by
      rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      have he : eval 0 (eval u F.derivative) * a = 1 := by
        rw [← fibre_eval,hu,← fibre_derivative,ha]
      simp only [v,eval_add,eval_mul,hz,mul_zero,zero_mul,zero_add,eval_C,b]
      rw [mul_neg,← mul_assoc,he,one_mul,neg_add_cancel]
    obtain ⟨l,hl⟩ := hv
    refine ⟨l,?_⟩
    calc
      eval (u+w) F = X ^ (d+1) * v := by
        rw [← hc,hq]
        dsimp only [v,w]
        ring
      _ = _ := by rw [hl,← mul_assoc,pow_succ _ (d+1)]

end
end ConjectureE.Hilbert
