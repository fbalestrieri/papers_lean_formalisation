import ConjectureE.BrauerGeometry.GaloisSpan

/-! # Invariant coefficients of a normalized system of forms -/

open Module MvPolynomial
namespace ConjectureE.Gabber.Param.Veronese
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] {m d n : ℕ}
    {ι : Type} {G : Fin (d+1) → MvPolynomial (Fin (m+1)) L}

variable [Infinite L] [FiniteDimensional F L] [IsGalois F L]

theorem invariant_form (p : MvPolynomial ι L)
    (h : ∀ (σ : Gal(L/F)) (x : ι → L), eval (σ ∘ x) p = σ (eval x p)) :
    ∃ q : MvPolynomial ι F, MvPolynomial.map (algebraMap F L) q = p := by
  have E (σ : Gal(L/F)) : MvPolynomial.map σ.toRingEquiv.toRingHom p = p := by
    apply MvPolynomial.funext
    intro x
    let y := σ.symm ∘ x
    have e : σ ∘ y = x := by ext i; simp [y]
    rw [← e,h σ y]
    exact (MvPolynomial.map_eval σ.toRingEquiv.toRingHom y p).symm
  apply mem_range_map_iff_coeffs_subset.mpr
  intro t ht
  obtain ⟨s,-,rfl⟩ := mem_coeffs_iff.mp ht
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  have he := congrArg (coeff s) (E σ)
  rw [coeff_map] at he
  exact he

omit [Infinite L] in
theorem Family.basepoint_free (H : Family G n) (x : Fin (m+1) → L) (hx : x ≠ 0) :
    ∃ i, eval x (G i) ≠ 0 := by
  by_contra! h
  have E : ∀ t ∈ Submodule.span L (Set.range G), eval x t = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht => obtain ⟨i,rfl⟩ := ht; exact h i
    | zero => rw [map_zero]
    | add f g _ _ hf hg => rw [map_add,hf,hg,zero_add]
    | smul a t _ ht => rw [smul_eq_C_mul,map_mul,ht,mul_zero]
  apply hx
  funext i
  have e := E _ (H.spans i i)
  rw [map_mul,map_pow,eval_X,← pow_succ,Nat.sub_add_cancel H.pos] at e
  exact eq_zero_of_pow_eq_zero e

variable {T : Gal(L/F) → (Fin (m+1) → L) → (Fin (m+1) → L)}

/-- Normalize by the value of one coordinate at a fixed nonzero
vector. The scalar discrepancy then cancels on all other vectors. -/
theorem Family.invariant (H : Family G n) (h : Semilinear T)
    (b : Basis (Fin (m+1)) L (Fin (m+1) → L)) (hb : ∀ i σ, T σ (b i) = b i)
    (he : ∀ σ, ∃ a : Lˣ, ∀ x i, eval (T σ x) (G i) = a.val * σ (eval x (G i))) :
    ∃ (c : L) (_ : c ≠ 0) (D : Fin (d+1) → MvPolynomial (Fin (m+1)) F),
      ∀ i, MvPolynomial.map (algebraMap F L) (D i) =
        c • linearSub ((Pi.basisFun L (Fin (m+1))).toMatrix b) (G i) := by
  obtain ⟨j,hj⟩ := H.basepoint_free (b 0) (b.ne_zero 0)
  let c := eval (b 0) (G j)
  let A := (Pi.basisFun L (Fin (m+1))).toMatrix b
  have E (i) : ∃ q, MvPolynomial.map (algebraMap F L) q =
      c⁻¹ • linearSub A (G i) := by
    apply invariant_form
    intro σ x
    obtain ⟨a,ha⟩ := he σ
    have hc : c = a.val * σ c := by
      have e := ha (b 0) j
      rw [hb] at e
      exact e
    have e : A.mulVec (σ ∘ x) = T σ (A.mulVec x) := (h.fixed_matrix hb x σ).symm
    rw [smul_eq_C_mul,map_mul,map_mul,eval_C,eval_C,eval_linear_self,eval_linear_self,
      e,ha,map_mul,map_inv₀]
    conv_lhs => rw [hc]
    rw [mul_inv_rev, mul_assoc,inv_mul_cancel_left₀ a.ne_zero]
  choose D hD using E
  exact ⟨c⁻¹,inv_ne_zero hj,D,hD⟩

end
end ConjectureE.Gabber.Param.Veronese
