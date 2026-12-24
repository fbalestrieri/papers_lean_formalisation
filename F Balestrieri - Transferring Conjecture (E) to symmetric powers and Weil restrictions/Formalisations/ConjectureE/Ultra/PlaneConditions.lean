import ConjectureE.Ultra.PlaneBlocks
import ConjectureE.LocalPoints.CurveConditions

/-! # A nonzero solution of all off-diagonal equations -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
variable {F R : Type} [Field F] [CommRing R] [Algebra F[X] R] (b : PowerBasis F[X] R)

variable {A B m : ℕ}

theorem field_kernel {I J : Type} [Fintype I] [Fintype J] (f : (I → F) → J → F)
    (hf : ∀ a c, f (a+c) = f a + f c) (hs : ∀ (r : F) c, f (r • c) = r • f c)
    (h : Fintype.card J < Fintype.card I) :
    ∃ c, c ≠ 0 ∧ f c = 0 := by
  let g : (I → F) →ₗ[F] (J → F) := ⟨⟨f,hf⟩,hs⟩
  have hn : ¬ Function.Injective g := fun he => h.not_ge (by
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective
      (f := g) he)
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨x,y,hxy,ne⟩ := hn
  exact ⟨x-y,sub_ne_zero.mpr ne,(map_sub g x y).trans (sub_eq_zero.mpr hxy)⟩

variable [Nontrivial R] [Algebra F R] (D : Derivation F R R)

abbrev Conditions (m N : ℕ) :=
  Fin m × {s : Fin b.dim // s ≠ topIndex b} × Fin b.dim × Fin N

def coefficients (t : Fin b.dim → R) (m N : ℕ) (c : ArrayIndex b.dim A B → F)
    (i : Conditions b m N) : F :=
  (coef b i.2.2.1 (equation b D t c i.1.val i.2.1.val)).coeff i.2.2.2.val

theorem coefficients_add (t : Fin b.dim → R) (m N : ℕ) (a c : ArrayIndex b.dim A B → F) :
    coefficients b D t m N (a+c) = coefficients b D t m N a + coefficients b D t m N c := by
  funext i
  rw [Pi.add_apply,coefficients,coefficients,coefficients,equation_add,map_add,coeff_add]

omit [Nontrivial R] in
theorem column_smul (r : F) (c : ArrayIndex b.dim A B → F) (n : ℕ) (j : Fin b.dim) :
    column b D (r • c) n j = base F R (C r) * column b D c n j := by
  simp only [column,series,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum,Finset.sum_mul,map_sum]

theorem coefficients_smul (t : Fin b.dim → R) (m N : ℕ) (r : F) (c : ArrayIndex b.dim A B → F) :
    coefficients b D t m N (r • c) = r • coefficients b D t m N c := by
  have he (n j) : equation b D t (r • c) n j = base F R (C r) * equation b D t c n j := by
    rw [equation,equation,column_smul,column_smul]
    ring
  funext i
  rw [Pi.smul_apply,smul_eq_mul,coefficients,coefficients,he,coef_mul_base,coeff_C_mul]

variable [IsScalarTower F F[X] R]

theorem auxiliary_coefficients (t : Fin b.dim → R) (ht : t (topIndex b) = 1)
    (h : m*(b.dim-1) < b.dim*B) :
    ∃ (A : ℕ) (c : ArrayIndex b.dim A B → F), c ≠ 0 ∧
      ∀ n < m, ∀ j, column b D c n j = t j * column b D c n (topIndex b) := by
  obtain ⟨K,hK⟩ := equation_cost b D t B m
  obtain ⟨A,hA⟩ := LocalPoints.Plane.choose_width _ _ _ K b.dim_pos h
  have hc : Fintype.card (Conditions b m (A+K+1)) < Fintype.card (ArrayIndex b.dim A B) := by
    have e : Fintype.card {s : Fin b.dim // s ≠ topIndex b} = b.dim-1 := by
      rw [Fintype.card_subtype_compl (fun s => s = topIndex b),Fintype.card_subtype_eq,Fintype.card_fin]
    simpa only [Conditions,ArrayIndex,Block,Fintype.card_prod,Fintype.card_fin,e] using hA
  obtain ⟨c,ne,hc⟩ := field_kernel _ (coefficients_add b D t _ _)
    (coefficients_smul b D t _ _) hc
  refine ⟨A,c,ne,?_⟩
  intro n hn j
  by_cases hj : j = topIndex b
  · rw [hj,ht,one_mul]
  change column b D c n j = _
  apply sub_eq_zero.mp
  apply b.basis.ext_elem
  intro i
  change coef b i (equation b D t c n j) = coef b i 0
  rw [map_zero]
  ext l
  rw [coeff_zero]
  by_cases hl : l < A+K+1
  · exact congrFun hc (⟨n,hn⟩,⟨j,hj⟩,i,⟨l,hl⟩)
  · exact coeff_eq_zero_of_natDegree_lt ((hK c n hn j i).trans_lt (by omega))

end Plane
end
end ConjectureE.Ultra
