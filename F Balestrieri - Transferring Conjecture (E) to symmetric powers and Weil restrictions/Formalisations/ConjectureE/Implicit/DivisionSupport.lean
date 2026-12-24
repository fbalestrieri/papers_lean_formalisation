import ConjectureE.Implicit.AvoidingZeros

/-! # Excluding extra zeros on the divisors of interest -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
open FiniteSupport
namespace Deformation
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R[X] S] (b : PowerBasis R[X] S)

variable (t w : R) (G : S) (m N D : ℕ)

abbrev constants (I : Type) := MvPolynomial.map (σ := I) (scalar S (R := R))

include b in
theorem support_line (I : Type) :
    Supported (constants (R := R) (S := S) I) (C (line t S)) := by
  intro T _ _ q hc hq he
  apply finite_mod b q hc hq (n := 0) (t := t) 0
  · intro i j
    rw [zero_mul,coeff_zero]
    exact bound_zero
  rwa [pow_zero,mul_one,add_zero]

theorem support_H {k : ℕ} (hk : k ≤ N) (cost : Cost b k) :
    Supported (constants (R := R) (S := S) (Vars b m N D)) (H b t m N D) := by
  intro T _ _ q hc hq he
  apply finite_mod b q hc hq (t := t) (n := N*(m+1)) (block b 0 (m*N+1))
  · intro i
    exact (Slim.mul cost (block_bound b (le_rfl : m*N+1 ≤ m*N+1))
      (Slim.const (bound_basis b i))).mono (by rw [Nat.mul_succ,mul_comm N m]; omega)
  rwa [pow_mul]

variable {F : Type} [Field F] (a : R →+* F) (hw : a w = 0)

def unitFactor : MvPolynomial (Vars b m N D) S :=
  U b m N D * (1 + C (scalar S w * G))

include hw in
theorem factor_mem :
    unitFactor b w G m N D - 1 ∈ Ideal.map (constants (S := S) _) (RingHom.ker (origin a)) := by
  let J := Ideal.map (constants (R := R) (S := S) (Vars b m N D)) (RingHom.ker (origin a))
  have h : block b ((m+1)*N+1) (D+1) ∈ J := by
    apply J.sum_mem
    intro i _
    apply J.mul_mem_left
    have H := Ideal.mem_map_of_mem (constants (R := R) (S := S) (Vars b m N D))
      (show X i ∈ RingHom.ker (origin a) by simp [origin])
    rw [constants,map_X] at H
    exact H
  have hw' : C (scalar S w * G) ∈ J := by
    rw [map_mul]
    apply J.mul_mem_right
    have H := Ideal.mem_map_of_mem (constants (R := R) (S := S) (Vars b m N D))
      (show C w ∈ RingHom.ker (origin a) by simp [origin,hw])
    rw [constants,map_C] at H
    exact H
  rw [unitFactor,U,map_one,add_mul,one_mul,add_assoc,add_sub_cancel_left]
  exact J.add_mem hw' (J.mul_mem_right _ h)

def loci (t' : R) : MvPolynomial (Vars b m N D) S :=
  H b t m N D * C (line t S) * C (line t' S)

include hw in
theorem avoids_loci {k : ℕ} (hk : k ≤ N) (cost : Cost b k) (t' : R) :
    Avoids (constants (S := S) _) (origin a) (loci b t m N D t') (unitFactor b w G m N D) := by
  have hm := factor_mem b w G m N D a hw
  exact ((avoids _ _ _ _ (support_H b t m N D hk cost) hm).union
    (avoids _ _ _ _ (support_line b t _) hm)).union
      (avoids _ _ _ _ (support_line b t' _) hm)

end Deformation
end
end ConjectureE.Implicit
