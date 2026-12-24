import ConjectureE.GeometricCohomology.ContractibleCohomology

/-! # Alternating faces and the cone identity for tuples -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Subdivision

open CategoryTheory AlgebraicTopology
open scoped Simplicial

variable {A B K : Type} [AddCommGroup K] {n : ℕ}

abbrev Tuple (A : Type) (n : ℕ) := Fin (n+1) → A

abbrev Form (A K : Type) (n : ℕ) := Tuple A n → K

def prepend (a : A) (v : Tuple A n) : Tuple A (n+1) := Fin.cons a v

def face (v : Tuple A (n+1)) (i : Fin (n+2)) : Tuple A n :=
  v ∘ i.succAbove

theorem face_zero (a : A) (v : Tuple A n) : face (prepend a v) 0 = v := by
  ext i
  simp [face,prepend]

theorem face_succ (a : A) (v : Tuple A (n+1)) (i : Fin (n+2)) :
    face (prepend a v) i.succ = prepend a (face v i) := by
  ext j
  cases j using Fin.cases <;> simp [face,prepend]

def d (A K : Type) [AddCommGroup K] (n : ℕ) : Form A K n →+ Form A K (n+1) where
  toFun u v := ∑ i : Fin (n+2), (-1 : ℤ)^i.val • u (face v i)
  map_zero' := by ext v; simp
  map_add' := by intros; ext v; simp [smul_add,Finset.sum_add_distrib]

theorem d_apply (u : Form A K n) (v : Tuple A (n+1)) :
    d A K n u v = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • u (face v i) := rfl

/-- Dual of coning a chain to a point. -/
def cone (a : A) (K : Type) [AddCommGroup K] (n : ℕ) :
    Form A K (n+1) →+ Form A K n where
  toFun u v := u (prepend a v)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cone_d (a : A) (u : Form A K (n+1)) :
    cone a K (n+1) (d A K (n+1) u) = u - d A K n (cone a K n u) := by
  ext v
  change d A K (n+1) u (prepend a v) = u v - d A K n (cone a K n u) v
  rw [d_apply,Fin.sum_univ_succ,d_apply]
  simp only [face_zero,Fin.val_zero,pow_zero,one_smul,face_succ,Fin.val_succ,
    pow_succ',neg_one_mul,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
  rfl

theorem d_zero (u : Form A K 0) (v : Tuple A 1) :
    d A K 0 u v = u (face v 0) - u (face v 1) := by
  rw [d_apply,Fin.sum_univ_two]
  simp [sub_eq_add_neg]

theorem d_d (u : Form A K n) : d A K (n+1) (d A K n u) = 0 := by
  induction n with
  | zero =>
    ext v
    rw [d_apply,Fin.sum_univ_three]
    simp only [d_zero,Fin.val_zero,Fin.val_one,Fin.val_two]
    have h₀ : face (face v 0) 0 = face (face v 1) 0 := by ext i; fin_cases i; rfl
    have h₁ : face (face v 0) 1 = face (face v 2) 0 := by ext i; fin_cases i; rfl
    have h₂ : face (face v 1) 1 = face (face v 2) 1 := by ext i; fin_cases i; rfl
    simp [h₀,h₁,h₂]
  | succ n ih =>
    ext v
    rw [← Fin.cons_self_tail v]
    change cone (v 0) K (n+2) (d A K _ (d A K _ u)) (Fin.tail v) = 0
    rw [cone_d,cone_d,map_sub,ih,sub_zero,sub_self]
    rfl

end Node.Subdivision

end
end ConjectureE.GeometricCohomology
