import ConjectureE.Implicit.DivisionJacobian

/-! # Finite modules cut out by a polynomial with scalar leading term -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
open Deformation
namespace FiniteSupport
variable {R S I T : Type} [CommRing R] [CommRing S] [Algebra R[X] S] (b : PowerBasis R[X] S)
    [CommRing T] [Algebra (MvPolynomial I R) T] (q : MvPolynomial I S →+* T)
    (hc : q.comp (MvPolynomial.map (scalar S (R := R))) = algebraMap (MvPolynomial I R) T)

def spanDeg (n : ℕ) : Submodule (MvPolynomial I R) T :=
  Submodule.span _ (Set.range fun i : Grid b n => q (C (axis b i.1.val i.2)))

theorem span_axis {e n : ℕ} (he : e ≤ n) (i : Fin b.dim) :
    q (C (axis b e i)) ∈ spanDeg b q n :=
  Submodule.subset_span ⟨(⟨e,Nat.lt_succ_of_le he⟩,i),rfl⟩

include hc in
theorem span_const {z : S} {n : ℕ} (h : Bound b n z) : q (C z) ∈ spanDeg b q n := by
  rw [← expand_grid b h,map_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_mul,map_mul]
  have e : q (C (base R S (Polynomial.C (part b i z)))) =
      algebraMap (MvPolynomial I R) T (C (part b i z)) := by
    rw [← hc,RingHom.comp_apply,map_C]
    rfl
  rw [e,← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (span_axis b q (Nat.le_of_lt_succ i.1.isLt) _)

include hc in
theorem span_any {p : MvPolynomial I S} (V : Submodule (MvPolynomial I R) T)
    (h : ∀ i, q (C (coeff i p)) ∈ V) : q p ∈ V := by
  rw [p.as_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  have e : monomial i (coeff i p) =
      MvPolynomial.map (scalar S (R := R)) (monomial i 1) * C (coeff i p) := by
    rw [map_monomial,map_one,← monomial_zero',monomial_mul,add_zero,one_mul]
  rw [e,map_mul,← RingHom.comp_apply q (MvPolynomial.map _),hc,← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (h i)

include hc in
theorem span_slim {p : MvPolynomial I S} {n : ℕ} (hp : Slim b n p) :
    q p ∈ spanDeg b q n :=
  span_any q hc _ (fun i => span_const b q hc (hp i))

include hc in
theorem finite (hq : Function.Surjective q) {n : ℕ}
    (h : ∀ i, q (C (axis b (n+1) i)) ∈ spanDeg b q n) :
    Module.Finite (MvPolynomial I R) T := by
  let V := spanDeg b q n
  have stable (w : T) (hw : w ∈ V) : q (C (x R S)) * w ∈ V := by
    induction hw using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j,rfl⟩ := ha
      rw [← map_mul,← map_mul,axis,← mul_assoc,← pow_succ']
      by_cases e : j.1.val = n
      · rw [e]
        exact h j.2
      exact span_axis b q (by have := j.1.isLt; omega) _
    | zero => rw [mul_zero]; exact V.zero_mem
    | add a c _ _ ha hc => rw [mul_add]; exact V.add_mem ha hc
    | smul a c _ ih => rw [mul_smul_comm]; exact V.smul_mem a ih
  have le (r : ℕ) : spanDeg b q r ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,i⟩,rfl⟩
    suffices ∀ m : ℕ, q (C (axis b m i)) ∈ V from this j.val
    intro m
    induction m with
    | zero => exact span_axis b q (Nat.zero_le _) _
    | succ m ih =>
      rw [axis,pow_succ',mul_assoc,map_mul,map_mul]
      exact stable _ ih
  have top : V = ⊤ := by
    refine eq_top_iff.mpr fun w _ => ?_
    obtain ⟨p,rfl⟩ := hq w
    apply span_any q hc
    intro i
    obtain ⟨m,hm⟩ := bounded b (coeff i p)
    exact le m (span_const b q hc hm)
  exact ⟨top ▸ (Submodule.fg_span (Set.finite_range
    fun i : Grid b n => q (C (axis b i.1.val i.2))) : V.FG)⟩

include hc in
theorem finite_mod (hq : Function.Surjective q) {t : R} {n : ℕ}
    (δ : MvPolynomial I S) (hd : ∀ i, Slim b n (δ * C (b.basis i)))
    (he : q (C (line t S * x R S^n) + δ) = 0) : Module.Finite (MvPolynomial I R) T := by
  apply finite b q hc hq (n := n)
  intro i
  have heq : axis b (n+1) i = line t S * x R S^n * b.basis i + scalar S t * axis b n i := by
    rw [axis,line,axis,pow_succ]
    ring
  have eq := congrArg (· * q (C (b.basis i))) he
  dsimp only at eq
  rw [map_add,add_mul,← map_mul,← map_mul,← map_mul q δ,zero_mul,add_eq_zero_iff_eq_neg] at eq
  rw [heq,map_add,map_add,eq]
  apply Submodule.add_mem _ (Submodule.neg_mem _ (span_slim b q hc (hd i)))
  exact span_const b q hc (((axis_bound b _ _).mul_base
    (show (Polynomial.C t).natDegree ≤ 0 by simp)).mono (by omega))

end FiniteSupport
end
end ConjectureE.Implicit
