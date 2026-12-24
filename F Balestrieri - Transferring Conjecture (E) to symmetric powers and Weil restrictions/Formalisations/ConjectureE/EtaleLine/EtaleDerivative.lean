import Mathlib.RingTheory.Etale.Kaehler

/-! # The translation vector field on an étale polynomial algebra -/

open Polynomial
open scoped TensorProduct
namespace ConjectureE.EtaleLine
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R B W : Type} [CommRing R] [CommRing B] [CommRing W]

open KaehlerDifferential

variable (R B) [Algebra R[X] B]

abbrev coord := algebraMap R[X] B X

variable [Algebra R B] [IsScalarTower R R[X] B] [Algebra.FormallyEtale R[X] B]

def cotangent : Ω[B⁄R] ≃ₗ[B] B :=
  (tensorKaehlerEquivOfFormallyEtale R R[X] B).symm ≪≫ₗ
    LinearEquiv.baseChange _ _ _ _ (polynomialEquiv R) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid R[X] B B

def diff : Derivation R B B := (cotangent R B).compDer (D R B)

theorem diff_apply (b : B) : diff R B b = cotangent R B (D R B b) := rfl

theorem diff_base (f : R[X]) :
    diff R B (algebraMap R[X] B f) = algebraMap R[X] B (derivative f) := by
  rw [diff_apply, cotangent, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearEquiv.baseChange_tmul, polynomialEquiv_D]
  simp [Algebra.smul_def]

theorem diff_coord : diff R B (coord R B) = 1 := by
  rw [coord, diff_base, derivative_X, map_one]

theorem differential (b : B) : D R B b = diff R B b • D R B (coord R B) := by
  apply (cotangent R B).injective
  rw [map_smul, ← diff_apply, ← diff_apply, diff_coord, smul_eq_mul, mul_one]

variable {R B}

theorem chain_rule [Algebra R W] (d : Derivation R W W) (f : B →ₐ[R] W) (b : B) :
    d (f b) = f (diff R B b) * d (f (coord R B)) := by
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower R B W := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have h := congrArg (d.compAlgebraMap B).liftKaehlerDifferential (differential R B b)
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def] at h
  exact h

theorem derivative_inv [Algebra R W] (d : Derivation R W W) {x y : W}
    (h : x*y = 1) (hx : d x = 1) : d y = -(y^2) := by
  have e := d.leibniz x y
  rw [h, d.map_one_eq_zero, hx, smul_eq_mul, smul_eq_mul, mul_one] at e
  calc d y = x*y*d y := by rw [h, one_mul]
       _ = -(y^2) := by linear_combination -y * e

theorem derivative_inv_pow [Algebra R W] (d : Derivation R W W) (y : W)
    (hy : d y = -(y^2)) (n : ℕ) : d (y^n) = -(n : W) * y^n * y := by
  rcases n with _|n
  · simp
  rw [d.leibniz_pow, hy, smul_eq_mul, nsmul_eq_mul, Nat.succ_sub_one, pow_succ]
  ring

/-- At the reciprocal chart, each differentiation gains one order of
vanishing at infinity, allowing a fixed denominator y^m. -/
theorem derivative_gain [Algebra R W] (d : Derivation R W W) (g : B →ₐ[R] W)
    (hy : d (g (coord R B)) = -(g (coord R B))^2) (m : ℕ) (b : W) (a : B)
    (h : g (coord R B)^m * b = g a) (n : ℕ) :
    ∃ c : B, g (coord R B)^m * d^[n] b = g (coord R B)^n * g c := by
  induction n with
  | zero => exact ⟨a,by simpa using h⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    have e := congrArg d hc
    rw [d.leibniz,d.leibniz,derivative_inv_pow d _ hy,
      derivative_inv_pow d _ hy,chain_rule d g c,hy] at e
    simp only [smul_eq_mul] at e
    refine ⟨((m : B) - n) * c - coord R B * diff R B c, ?_⟩
    rw [Function.iterate_succ_apply',map_sub,map_mul,map_mul,map_sub,map_natCast,
      map_natCast,pow_succ]
    linear_combination e + (m : W) * g (coord R B) * hc

variable {C : Type} [CommRing C] [Algebra R[X] C] [Algebra R C] [IsScalarTower R R[X] C]
    [Algebra.FormallyEtale R[X] C] [Algebra R W]

/-- Iteration on the first chart eventually lies in every prescribed power
of the parameter on the chart at infinity. -/
theorem derivative_deep (f : B →ₐ[R] W) (g : C →ₐ[R] W)
    (inv : f (coord R B) * g (coord R C) = 1)
    (hW : @IsLocalization.Away _ _ (coord R B) W _ f.toRingHom.toAlgebra)
    (hC : @IsLocalization.Away _ _ (coord R C) W _ g.toRingHom.toAlgebra)
    (b : B) (N : ℕ) :
    ∃ (l : ℕ) (c : C), f ((diff R B)^[l] b) = g (coord R C) ^ N * g c := by
  obtain ⟨m,a,ha⟩ : ∃ (m : ℕ) (a : C), g (coord R C) ^ m * f b = g a := by
    letI := g.toRingHom.toAlgebra
    obtain ⟨m,a,he⟩ := IsLocalization.Away.surj (coord R C) (f b)
    exact ⟨m,a,(mul_comm _ _).trans he⟩
  letI := f.toRingHom.toAlgebra
  letI := ((algebraMap B W).comp (algebraMap R[X] B)).toAlgebra
  haveI : IsScalarTower R[X] B W := .of_algebraMap_eq' rfl
  haveI : IsScalarTower R B W := .of_algebraMap_eq' f.comp_algebraMap.symm
  haveI : IsScalarTower R R[X] W := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R B W, IsScalarTower.algebraMap_apply R R[X] B]
    rfl
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := W) (.powers (coord R B))
  haveI := Algebra.FormallyEtale.comp R[X] B W
  let d := diff R W
  have hx : d (f (coord R B)) = 1 := diff_coord R W
  have hy := derivative_inv d inv hx
  have nat (n : ℕ) : f ((diff R B)^[n] b) = d^[n] (f b) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, chain_rule d f,
        hx, mul_one]
  obtain ⟨c,hc⟩ := derivative_gain d g hy m (f b) a ha (m+N)
  refine ⟨m+N,c,?_⟩
  rw [nat]
  have hu : IsUnit (g (coord R C)) := isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans inv⟩
  apply (hu.pow m).mul_left_cancel
  rw [hc,pow_add,mul_assoc]

end
end ConjectureE.EtaleLine
