import ConjectureE.LocalPoints.CurveBlocks

/-! # The linear conditions in the auxiliary polynomial construction -/

namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] {p : ℕ}

open Filter

open Polynomial

namespace Plane
variable [Algebra ℤ[X] R] (b : PowerBasis ℤ[X] R)

variable {A B m : ℕ}

theorem integer_kernel {I J : Type} [Fintype I] [Fintype J] (f : (I → ℤ) → J → ℤ)
    (hf : ∀ a c, f (a+c) = f a + f c) (h : Fintype.card J < Fintype.card I) :
    ∃ c, c ≠ 0 ∧ f c = 0 := by
  let g : (I → ℤ) →+ (J → ℤ) :=
    ⟨⟨f,by simpa using (hf 0 0).symm⟩,hf⟩
  have hn : ¬ Function.Injective g := fun he => h.not_ge (by
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective
      (f := g.toIntLinearMap) he)
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨x,y,hxy,ne⟩ := hn
  exact ⟨x-y,sub_ne_zero.mpr ne,(map_sub g x y).trans (sub_eq_zero.mpr hxy)⟩

theorem choose_width (d B m K : ℕ) (hd : 0 < d) (h : m*(d-1) < d*B) :
    ∃ A : ℕ, m*((d-1)*(d*(A+K+1))) < (d*A)*(d*B) := by
  let A := m*(d-1)*(K+1)+1
  refine ⟨A,?_⟩
  calc
    _ = d * (m*(d-1)*A + m*(d-1)*(K+1)) := by ring
    _ < d * (m*(d-1)*A + A) := Nat.mul_lt_mul_of_pos_left
      (Nat.add_lt_add_left (show m*(d-1)*(K+1) < A from Nat.lt_succ_self _) _) hd
    _ = (d*A)*(m*(d-1)+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem choose_order (d C : ℕ) (hd : 0 < d) :
    ∃ B m : ℕ, B + C < m ∧ m*(d-1) < d*B := by
  let B := d * (C+1)
  refine ⟨B,B+C+1,by omega,?_⟩
  have h : (B+C+1)*d = d*B + B := by dsimp [B]; ring
  rw [Nat.mul_sub,Nat.mul_one,h]
  have hB : 0 < B := Nat.mul_pos hd (Nat.succ_pos C)
  have : 0 < d * B := Nat.mul_pos hd hB
  omega

variable [Nontrivial R] (D : Derivation ℤ R R)

abbrev Conditions (m N : ℕ) :=
  Fin m × {s : Fin b.dim // s ≠ topIndex b} × Fin b.dim × Fin N

def coefficients (t : Fin b.dim → R) (m N : ℕ) (c : ArrayIndex b.dim A B → ℤ)
    (i : Conditions b m N) : ℤ :=
  (coef b i.2.2.1 (equation b D t c i.1.val i.2.1.val)).coeff i.2.2.2.val

theorem coefficients_add (t : Fin b.dim → R) (m N : ℕ) (a c : ArrayIndex b.dim A B → ℤ) :
    coefficients b D t m N (a+c) = coefficients b D t m N a + coefficients b D t m N c := by
  funext i
  rw [Pi.add_apply,coefficients,coefficients,coefficients,equation_add,map_add,coeff_add]

theorem auxiliary_coefficients (t : Fin b.dim → R) (ht : t (topIndex b) = 1)
    (h : m*(b.dim-1) < b.dim*B) :
    ∃ (A : ℕ) (c : ArrayIndex b.dim A B → ℤ), c ≠ 0 ∧
      ∀ n < m, ∀ j, column b D c n j = t j * column b D c n (topIndex b) := by
  obtain ⟨K,hK⟩ := equation_cost b D t B m
  obtain ⟨A,hA⟩ := choose_width _ _ _ K b.dim_pos h
  have hc : Fintype.card (Conditions b m (A+K+1)) < Fintype.card (ArrayIndex b.dim A B) := by
    have e : Fintype.card {s : Fin b.dim // s ≠ topIndex b} = b.dim-1 := by
      rw [Fintype.card_subtype_compl (fun s => s = topIndex b),Fintype.card_subtype_eq,Fintype.card_fin]
    simpa only [Conditions,ArrayIndex,Block,Fintype.card_prod,Fintype.card_fin,e] using hA
  obtain ⟨c,ne,hc⟩ := integer_kernel _ (coefficients_add b D t _ _) hc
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
end ConjectureE.LocalPoints
