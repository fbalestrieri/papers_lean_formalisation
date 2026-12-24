import ConjectureE.Implicit.DivisionSolution
import ConjectureE.CurveMap.BoundaryValuation

/-! # Growth of the moving equation at infinity -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
open Deformation
namespace Growth
variable {R S K : Type} [CommRing R] [CommRing S] [Algebra R[X] S] (b : PowerBasis R[X] S)
    [Field K] (V : ValuationSubring K) (φ : S →+* K)
    (hc : ∀ a : R, φ (scalar S a) ∈ V)

include hc in
theorem scaled_polynomial {s : K} (hs : s ∈ V)
    (ht : φ (x R S) * s ∈ V) {p : R[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    φ (base R S p) * s ^ n ∈ V := by
  rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le h),map_sum,map_sum,
    Finset.sum_mul]
  apply V.sum_mem
  intro i hi
  have he : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [map_mul,map_pow,map_mul,map_pow]
  have e : s^n = s^i * s^(n-i) := by rw [← pow_add,Nat.add_sub_of_le he]
  rw [e,← mul_assoc,mul_assoc _ (_^i) (s^i),← mul_pow]
  exact mul_mem (mul_mem (hc _) (pow_mem ht _)) (pow_mem hs _)

include hc in
theorem scaled [Nontrivial S] {s : K} (hs : s ∈ V)
    (ht : φ (x R S) * s ∈ V) {z : S} {n : ℕ}
    (h : ∀ i, Bound b n (z * b.basis i)) :
    φ z * s^n ∈ V := by
  let M := Submodule.span V (Set.range fun i => φ (b.basis i))
  have hm (i : Fin b.dim) : φ (b.basis i) ∈ M := Submodule.subset_span (Set.mem_range_self i)
  have he : M ≠ ⊥ := by
    intro he
    have H := hm (firstIndex b)
    rw [he,Submodule.mem_bot,b.basis_eq_pow,firstIndex,Fin.val_mk,pow_zero,map_one] at H
    exact one_ne_zero H
  have st (w : K) (hw : w ∈ M) : (φ z * s^n) • w ∈ M := by
    induction hw using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      rw [smul_eq_mul,mul_right_comm,← map_mul,← expand b (z * _),map_sum,Finset.sum_mul]
      apply M.sum_mem
      intro j _
      rw [map_mul,mul_right_comm]
      let c : V := ⟨_,scaled_polynomial V φ hc hs ht (h i j)⟩
      exact M.smul_mem c (hm j)
    | zero => rw [smul_zero]; exact M.zero_mem
    | add a c _ _ ha hc => rw [smul_add]; exact M.add_mem ha hc
    | smul a c _ ih => rw [smul_comm]; exact M.smul_mem a ih
  have hint := isIntegral_of_smul_mem_submodule M he (Submodule.fg_span (Set.finite_range _)) _ st
  obtain ⟨v,hv⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  exact hv ▸ v.property

include b hc in
theorem finite_values [Nontrivial S] (ht : φ (x R S) ∈ V) (z : S) : φ z ∈ V := by
  obtain ⟨n,h⟩ := finite_bound b (fun i => z * b.basis i)
  simpa only [one_pow,mul_one] using scaled b V φ hc V.one_mem (by rwa [mul_one]) h

variable {I : Type} (f : MvPolynomial I S →+* K)

include hc in
theorem scaled_slim [Nontrivial S] {s : K} (hs : s ∈ V)
    (ht : φ (x R S) * s ∈ V) (he : f.comp C = φ) (hv : ∀ i, f (X i) ∈ V)
    {g : MvPolynomial I S} {k n : ℕ} (cost : Cost b k) (hg : Slim b n g) :
    f g * s^(n+k) ∈ V := by
  rw [g.as_sum,map_sum,Finset.sum_mul]
  apply V.sum_mem
  intro i _
  rw [monomial_eq,map_mul,← RingHom.comp_apply f C,he,mul_right_comm]
  apply mul_mem
  · exact scaled b V φ hc hs ht (fun j => cost (hg i) (bound_basis b j))
  rw [Finsupp.prod,map_prod]
  exact V.prod_mem fun j _ => by rw [map_pow]; exact pow_mem (hv j) _

end Growth
end
end ConjectureE.Implicit
