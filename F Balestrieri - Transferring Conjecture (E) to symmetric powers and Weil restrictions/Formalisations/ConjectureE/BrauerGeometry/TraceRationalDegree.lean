import ConjectureE.BrauerGeometry.TraceConstants
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.FieldTheory.RatFunc.Degree

/-! # Infinite divisibility of regular functions forces algebraicity -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open Polynomial
open scoped TensorProduct

theorem degree_power {u : RatFunc k} (hu : u ≠ 0) (n : ℕ) :
    (u^n).intDegree = n * u.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,RatFunc.intDegree_mul (pow_ne_zero _ hu) hu,ih,Nat.cast_succ,add_mul,one_mul]

theorem no_all_roots (k : Type) [Field k] (L : Type) [Field L] [Algebra (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L]
    (h : ∀ n : ℕ, 0 < n → ∃ b : L, b^n = algebraMap (RatFunc k) L RatFunc.X) : False := by
  let d := Module.finrank (RatFunc k) L
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨b,hb⟩ := h (d+1) (by omega)
  let a := Algebra.norm (RatFunc k) b
  have he : a^(d+1) = RatFunc.X^d := by
    unfold a
    rw [← map_pow,hb,Algebra.norm_algebraMap]
  have ha : a ≠ 0 := fun h => (pow_ne_zero d RatFunc.X_ne_zero)
    (he.symm.trans (by rw [h,zero_pow (by omega)]))
  have hm := congrArg RatFunc.intDegree he
  rw [degree_power ha,degree_power RatFunc.X_ne_zero,RatFunc.intDegree_X,mul_one,Nat.cast_succ] at hm
  by_cases hy : a.intDegree ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos (by omega : (0 : ℤ) ≤ d+1) hy
    omega
  have := mul_le_mul_of_nonneg_left (by omega : 1 ≤ a.intDegree) (by omega : (0 : ℤ) ≤ d+1)
  omega

/-- On an affine integral variety, a function admitting roots of every order
is algebraic over the ground field. A closed point on its putative generic
fibre would put roots of every order in a finite extension of k(t). -/
theorem algebraic_of_roots (k : Type) [Field k] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (x : A) (h : ∀ n : ℕ, 0 < n → ∃ y : A, y^n = x) :
    IsAlgebraic k x := by
  by_contra ht
  have hi : Function.Injective (aeval (R := k) x) :=
    transcendental_iff_injective.mp ht
  letI : Algebra k[X] A := (aeval (R := k) x).toRingHom.toAlgebra
  haveI : IsScalarTower k k[X] A :=
    IsScalarTower.of_algebraMap_eq fun t => ((aeval (R := k) x).commutes t).symm
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] A
  let T := RatFunc k ⊗[k[X]] A
  haveI : Nontrivial T := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
    k[X] (RatFunc k) A (IsFractionRing.injective _ _) hi
  obtain ⟨m,hm⟩ := Ideal.exists_maximal T
  letI := Ideal.Quotient.field m
  haveI := finite_of_finite_type_of_isJacobsonRing (RatFunc k) (T ⧸ m)
  let f : A →ₐ[k[X]] T := Algebra.TensorProduct.includeRight
  have hf : f x = algebraMap (RatFunc k) T RatFunc.X := by
    have e : algebraMap k[X] A X = x := aeval_X x
    rw [← e,f.commutes,IsScalarTower.algebraMap_apply k[X] (RatFunc k) T,RatFunc.algebraMap_X]
  apply no_all_roots k (T ⧸ m)
  intro n hn
  obtain ⟨y,hy⟩ := h n hn
  refine ⟨Ideal.Quotient.mk m (f y),?_⟩
  rw [← map_pow,← map_pow,hy,hf]
  rfl

end
end ConjectureE.BrauerGeometry.Trace
