import ConjectureE.Ultra.PlaneConditions
import ConjectureE.LocalPoints.AuxiliaryFunction
import ConjectureE.Ultra.TensorDerivatives
import Mathlib.RingTheory.Flat.Basic

/-! # The auxiliary function on the square of a plane curve -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
variable {F R : Type} [Field F] [CommRing R] [Algebra F[X] R] (b : PowerBasis F[X] R)

open scoped TensorProduct
variable [Algebra F R] [IsScalarTower F F[X] R] {A B m : ℕ}

def row (c : ArrayIndex b.dim A B → F) (i : Block b.dim A) :=
  combination b (fun j => c (i,j))

def auxiliary (c : ArrayIndex b.dim A B → F) : R ⊗[F] R :=
  ∑ i : Block b.dim A, (term b i) ⊗ₜ[F] (row b c i)

theorem auxiliary_ne {c : ArrayIndex b.dim A B → F} (hc : c ≠ 0) : auxiliary b c ≠ 0 := by
  intro he
  have H := (term_independent b A).tmul_of_flat_left (term_independent b B)
  rw [Fintype.linearIndependent_iff] at H
  apply hc
  funext i
  apply H c _ i
  rw [Fintype.sum_prod_type,← he]
  simp only [auxiliary,row,combination_eq,← Algebra.smul_def,TensorProduct.tmul_sum,
    TensorProduct.tmul_smul]

abbrev left (F R : Type) [Field F] [CommRing R] [Algebra F R] : R →ₐ[F] R ⊗[F] R :=
  Algebra.TensorProduct.includeLeft

abbrev right (F R : Type) [Field F] [CommRing R] [Algebra F R] : R →ₐ[F] R ⊗[F] R :=
  Algebra.TensorProduct.includeRight

omit [Algebra F[X] R] [IsScalarTower F F[X] R] in
theorem mul_tmul (F : Type) [Field F] [Algebra F R] (a c : R) : left F R a * right F R c = a ⊗ₜ[F] c := by
  rw [left,right,Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

variable (D : Derivation F R R)

omit [IsScalarTower F F[X] R] in
theorem auxiliary_on_fibre {T : Type} [CommRing T] (π : R ⊗[F] R →+* T)
    (hx : (π.comp (left F R).toRingHom).comp (base F R) =
      (π.comp (right F R).toRingHom).comp (base F R))
    (c : ArrayIndex b.dim A B → F) (n : ℕ) :
    π ((firstD D)^[n] (auxiliary b c)) =
      ∑ j, π (left F R (column b D c n j)) * π (right F R (b.basis j)) := by
  have he (P : F[X]) : π (right F R (base F R P)) = π (left F R (base F R P)) :=
    DFunLike.congr_fun hx.symm P
  rw [auxiliary,LocalPoints.Plane.iter_sum,map_sum]
  simp_rw [iter_tmul,← mul_tmul F,map_mul,row,combination,map_sum,map_mul,he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [column,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul]
  ring

def gap (F : Type) [Field F] [Algebra F R] (a : R) :=
  left F R a - right F R a

omit [Algebra F[X] R] [IsScalarTower F F[X] R] in
theorem firstD_gap (a : R) : firstD D (gap F a) = left F R (D a) := by
  simp only [gap,map_sub,left,right,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,firstD_tmul,D.map_one_eq_zero,
    TensorProduct.zero_tmul,sub_zero]

omit [IsScalarTower F F[X] R] in
theorem auxiliary_vanish [Nontrivial R] {T : Type} [CommRing T] (π : R ⊗[F] R →+* T)
    (hx : (π.comp (left F R).toRingHom).comp (base F R) =
      (π.comp (right F R).toRingHom).comp (base F R))
    (c : ArrayIndex b.dim A B → F) (n : ℕ) (t : Fin b.dim → R)
    (diag : ∀ (T : Type) [CommRing T] (f g : R →+* T), f.comp (base F R) = g.comp (base F R) →
        (g b.gen - f b.gen) * (∑ i, f (t i) * g (b.basis i)) = 0)
    (he : ∀ j, column b D c n j = t j * column b D c n (topIndex b)) :
    π ((right F R b.gen - left F R b.gen) * (firstD D)^[n] (auxiliary b c)) = 0 := by
  let f := π.comp (left F R).toRingHom
  let g := π.comp (right F R).toRingHom
  have hc' := auxiliary_on_fibre b D π (by exact hx) c n
  rw [map_mul,map_sub,hc']
  change (g b.gen - f b.gen) * (∑ j, f (column b D c n j) * g (b.basis j)) = 0
  let u := column b D c n (topIndex b)
  have hc : (∑ j, f (column b D c n j) * g (b.basis j)) =
      (∑ j, f (t j) * g (b.basis j)) * f u := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [he j,map_mul]; dsimp [u]; ring
  rw [hc,← mul_assoc,diag T f g hx,zero_mul]

variable [Nontrivial R] [CharZero F]

/-- At every order below m the column equations kill the jets away from
the diagonal. A power of the separant pays for multiplicities. -/
theorem auxiliary_order {B m : ℕ} (h : m*(b.dim-1) < b.dim*B) :
    ∃ (A : ℕ) (c : ArrayIndex b.dim A B → F), c ≠ 0 ∧
      gap F (x F R)^m ∣ (left F R (D (x F R)))^(LocalPoints.loss m) *
        ((right F R b.gen - left F R b.gen)^m * auxiliary b c) := by
  obtain ⟨t,ht,diag⟩ := diagonal b
  obtain ⟨A,c,ne,he⟩ := auxiliary_coefficients b D t ht h
  refine ⟨A,c,ne,?_⟩
  rw [← firstD_gap]
  apply order_with_weight F (firstD D)
  intro n hn
  let I := Ideal.span {gap F (x F R)}
  let π := Ideal.Quotient.mk I
  let f := π.comp (left F R).toRingHom
  let g := π.comp (right F R).toRingHom
  have hx : f.comp (base F R) = g.comp (base F R) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · change π (left F R (base F R (C a))) = π (right F R (base F R (C a)))
      rw [base_C,AlgHom.commutes,AlgHom.commutes]
    · change π (left F R (x F R)) = π (right F R (x F R))
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.subset_span (by exact Set.mem_singleton _))
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  exact auxiliary_vanish b D (T := (R ⊗[F] R) ⧸ I) π hx c n t diag (he n hn)

end Plane
end
end ConjectureE.Ultra
