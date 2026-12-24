import ConjectureE.Tsen.FunctionFieldForms

/-! # Determinants of linear families over C₁ fields -/

open MvPolynomial
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.Tsen
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {ι J F L : Type} [Field F] [Field L] [Algebra F L]

def COne (F : Type) [Field F] : Prop :=
  ∀ {I : Type} [Fintype I] (P : MvPolynomial I F), eval 0 P = 0 →
    P.totalDegree < Fintype.card I → ∃ x : I → F, x ≠ 0 ∧ eval x P = 0

theorem project_polynomial (P : MvPolynomial ι L) (r : L →ₗ[F] F) :
    ∃ Q : MvPolynomial ι F, Q.totalDegree ≤ P.totalDegree ∧
      ∀ x : ι → F, eval x Q = r (eval (algebraMap F L ∘ x) P) := by
  classical
  let Q : MvPolynomial ι F := ∑ m ∈ P.support, monomial m (r (coeff m P))
  refine ⟨Q,totalDegree_finsetSum_le fun m hm =>
    (totalDegree_monomial_le _ _).trans (le_totalDegree hm),fun x => ?_⟩
  rw [eval_eq (algebraMap F L ∘ x),map_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [eval_monomial,Finsupp.prod]
  let a := ∏ j ∈ m.support, x j ^ m j
  have he : (∏ j ∈ m.support, (algebraMap F L ∘ x) j ^ m j) = algebraMap F L a := by
    simp [a,map_prod]
  rw [he,mul_comm (coeff m P),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

variable [Fintype ι] [Fintype J] [DecidableEq J]

def detPoly (A : ι → Matrix J J L) : MvPolynomial ι L :=
  (Matrix.of fun i j => ∑ s, X s * C (A s i j)).det

theorem detPoly_eval (A : ι → Matrix J J L) (x : ι → L) :
    eval x (detPoly A) = (∑ s, x s • A s).det := by
  rw [detPoly,RingHom.map_det]
  congr 1
  ext i j
  change eval x (∑ s, X s * C (A s i j)) = _
  simp [Matrix.sum_apply]

theorem detPoly_degree (A : ι → Matrix J J L) :
    (detPoly A).totalDegree ≤ Fintype.card J := by
  rw [detPoly,Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  refine (totalDegree_mul _ _).trans ?_
  have hc (z : ℤ) : totalDegree (z : MvPolynomial ι L) = 0 := by
    rw [← map_intCast (C : L →+* MvPolynomial ι L),totalDegree_C]
  rw [hc,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  apply le_trans _ (show (∑ _ : J, 1 : ℕ) ≤ Fintype.card J by simp)
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.of_apply]
  apply totalDegree_finsetSum_le
  exact fun _ _ => (totalDegree_mul _ _).trans (by simp)

/-- Only the determinant values need be rational over the base field.
Projecting their coefficients back to F preserves these values. -/
theorem singular_combination [Nonempty J] (h : COne F)
    (A : ι → Matrix J J L) (hd : Fintype.card J < Fintype.card ι)
    (fixed : ∀ x : ι → F, ∃ z : F, algebraMap F L z = (∑ i, algebraMap F L (x i) • A i).det) :
    ∃ x : ι → F, x ≠ 0 ∧ (∑ i, algebraMap F L (x i) • A i).det = 0 := by
  obtain ⟨r,hr⟩ := (Algebra.linearMap F L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F L).injective)
  obtain ⟨Q,hQ,hq⟩ := project_polynomial (detPoly A) r
  have eq (x : ι → F) : algebraMap F L (eval x Q) = (∑ i, algebraMap F L (x i) • A i).det := by
    obtain ⟨z,hz⟩ := fixed x
    rw [hq,detPoly_eval]
    change algebraMap F L (r (∑ i, algebraMap F L (x i) • A i).det) = _
    rw [← hz]
    exact congrArg (algebraMap F L) (DFunLike.congr_fun hr z)
  have zero : eval 0 Q = 0 := (algebraMap F L).injective (by rw [eq]; simp [Matrix.det_zero])
  obtain ⟨x,hx,he⟩ := h Q zero ((hQ.trans (detPoly_degree A)).trans_lt hd)
  exact ⟨x,hx,(eq x).symm.trans (by rw [he,map_zero])⟩

end
end ConjectureE.Tsen
