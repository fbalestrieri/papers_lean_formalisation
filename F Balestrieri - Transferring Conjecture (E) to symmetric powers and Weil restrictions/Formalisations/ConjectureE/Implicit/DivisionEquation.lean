import ConjectureE.Implicit.ImplicitBlocks

/-! # An equation giving divisibility of differences of nearby points -/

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

variable (t w : R) (G : S) (m N D : ℕ)

abbrev width := (m+1)*N+1+D

abbrev scalar (S : Type) [CommRing S] [Algebra R[X] S] := (base R S).comp Polynomial.C

def line (S : Type) [CommRing S] [Algebra R[X] S] := x R S - scalar S t

def target := line t S + scalar S w * G

def source := line t S * (x R S ^ N) ^ (m+1)

abbrev Vars (D : ℕ) := Grid b (width m N D)

def H : MvPolynomial (Vars b m N D) S :=
  C (source t (S := S) m N) + block b 0 (m*N+1)

def Q : MvPolynomial (Vars b m N D) S :=
  C (x R S ^ N) + block b (m*N+1) N

def U : MvPolynomial (Vars b m N D) S :=
  C 1 + block b ((m+1)*N+1) (D+1)

/-- For n = m + 1 and abscissa T, at the distinguished point these
polynomials specialise to H = (T − t) T^(nN), Q = T^N and U = 1.
The deformations satisfy H U = (T − t + w G) Q^n. -/
def system : MvPolynomial (Vars b m N D) S :=
  H b t m N D * U b m N D - C (target t w G) * Q b m N D ^ (m+1)

theorem system_origin :
    constantCoeff (system b t w G m N D) = -(scalar S w * (G * (x R S ^ N) ^ (m+1))) := by
  simp only [system,H,Q,U,map_sub,map_mul,map_add,map_pow,constantCoeff_C,block_origin,add_zero,
    mul_one,source,target]
  ring

theorem system_linear (i : Vars b m N D) :
    linear i (system b t w G m N D) =
      select b i 0 (m*N+1) +
        source t (S := S) m N * select b i ((m+1)*N+1) (D+1) -
        target t w G * (((m+1 : ℕ) : S) * (x R S ^ N)^m * select b i (m*N+1) N) := by
  simp only [system,H,Q,U,linear_sub,linear_mul,linear_pow,linear_add,linear_C,block_linear,
    map_add,constantCoeff_C,block_origin,add_zero,zero_add,mul_one,zero_mul,Nat.add_sub_cancel]

theorem line_eq : line t S = base R S (Polynomial.X - Polynomial.C t) := by
  rw [map_sub]
  rfl

theorem source_eq : source t m N (S := S) =
    base R S ((Polynomial.X - Polynomial.C t) * Polynomial.X^((m+1)*N)) := by
  rw [source,line_eq,map_mul,map_pow,mul_comm (m+1),pow_mul]

theorem source_bound :
    ((Polynomial.X - Polynomial.C t) * Polynomial.X^((m+1)*N)).natDegree ≤ (m+1)*N+1 := by
  rw [add_comm ((m+1)*N) 1]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    (Polynomial.natDegree_X_sub_C_le _) (Polynomial.natDegree_X_pow_le _))

variable [Nontrivial S]

theorem bound_scalar {n : ℕ} {P : R[X]} (hp : P.natDegree ≤ n) :
    Bound b n (base R S P) := by
  simpa only [add_zero,mul_one] using (bound_one b).mul_base hp

theorem bound_H {k : ℕ} (hk : k ≤ N) (cost : Cost b k) :
    Slim b (width m N D) (H b t m N D * U b m N D) := by
  have h : Slim b D (U b m N D) :=
    (Slim.const ((bound_one b).mono (Nat.zero_le _))).add (block_bound b le_rfl)
  rw [H,add_mul,source_eq]
  exact (Slim.scale (source_bound t m N) h).add
    ((Slim.mul cost (block_bound b (le_rfl : m*N+1 ≤ m*N+1)) h).mono
      (by rw [Nat.succ_mul]; omega))

theorem bound_Q : Slim b N (Q b m N D) := by
  have h : Bound b N (x R S ^ N) := by
    rw [x,← map_pow]
    exact bound_scalar b (Polynomial.natDegree_X_pow_le _)
  exact (Slim.const h).add (block_bound b (Nat.le_succ _))

theorem bound_target {d : ℕ} (hg : Bound b d G) :
    Bound b (d+1) (target t w G) := by
  rw [target,line_eq]
  exact ((bound_scalar b (Polynomial.natDegree_X_sub_C_le _)).mono (by omega)).add
    ((hg.mul_base (show (Polynomial.C w).natDegree ≤ 0 by simp)).mono (by omega))

theorem bound_system {k d : ℕ} (hk : k ≤ N) (cost : Cost b k)
    (hg : Bound b d G) (hd : d+(m+1)*k+k ≤ D) :
    Slim b (width m N D) (system b t w G m N D) := by
  apply (bound_H b t m N D hk cost).sub
  exact (Slim.mul cost (Slim.const (bound_target b t w G hg))
    (Slim.pow cost (bound_Q b m N D) (m+1))).mono
    (by unfold width; rw [Nat.mul_add]; omega)

end Deformation
end
end ConjectureE.Implicit
