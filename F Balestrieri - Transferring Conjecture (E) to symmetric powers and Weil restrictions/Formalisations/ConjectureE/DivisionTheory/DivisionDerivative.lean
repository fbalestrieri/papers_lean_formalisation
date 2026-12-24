import Mathlib.RingTheory.Derivation.MapCoeffs

/-! # Integrality of the different times a derivative -/

namespace ConjectureE.DivisionTheory.Division
open Polynomial
variable {k L R : Type} [Field k] [Field L] [CommRing R] [Algebra k L] [Algebra R L]

theorem integral_derivative (D : Derivation k L L)
    (hD : ∀ a : R, IsIntegral R (D (algebraMap R L a))) (x : integralClosure R L)
    (P : Polynomial (integralClosure R L))
    (hp : ∀ i, ∃ a : R, algebraMap R L a = (P.coeff i).val) (he : P.eval x = 0) :
    IsIntegral R (D x.val * (P.derivative.eval x).val) := by
  let v : integralClosure R L →+* L := (integralClosure R L).val.toRingHom
  have E := D.apply_eval_eq (v x) (P.map v)
  rw [eval_map_apply,he,map_zero,map_zero,derivative_map,eval_map_apply,smul_eq_mul] at E
  change IsIntegral R (D (v x) * v (P.derivative.eval x))
  rw [mul_comm,eq_neg_of_add_eq_zero_right E.symm]
  apply IsIntegral.neg
  change IsIntegral R (∑ i ∈ (D.mapCoeffs (P.map v)).support,
    (v x) ^ i * D ((P.map v).coeff i))
  refine IsIntegral.sum _ (fun i _ => (IsIntegral.pow (show IsIntegral R (v x) from x.property) i).mul ?_)
  rw [coeff_map]
  obtain ⟨a,ha⟩ := hp i
  change IsIntegral R (D (P.coeff i).val)
  rw [← ha]
  exact hD a
end ConjectureE.DivisionTheory.Division
