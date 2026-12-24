import ConjectureE.Disc.DiscTangent
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion

/-! # Infinitely many distinct arcs through a closed point of a smooth affine -/

open scoped PowerSeries
namespace ConjectureE.Disc
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {F A L : Type} [Field F] [CommRing A] [Algebra F A] [Field L] [Algebra F L]

/-- The two filtrations by all powers and by even powers are cofinal. -/
theorem complete_square (I : Ideal A) [IsAdicComplete I A] : IsAdicComplete (I^2) A := by
  have le (n : ℕ) : (I ^ 2)^n ≤ I^n := by
    rw [← pow_mul]
    exact Ideal.pow_le_pow_right (by omega)
  rw [isAdicComplete_iff]
  constructor
  · constructor
    intro x h
    exact IsHausdorff.haus' (I := I) x fun n =>
      (h n).mono (Submodule.smul_mono (le n) le_rfl)
  · constructor
    intro f h
    obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I := I) f (fun {m n} hmn =>
      (h hmn).mono (Submodule.smul_mono (le m) le_rfl))
    exact ⟨x, fun n => (h (show n ≤ 2*n by omega)).trans (by rw [← pow_mul]; exact hx _)⟩

open PowerSeries

namespace Tangent
variable {x : A →ₐ[F] L} (t : Tangent x) (u : L)

abbrev square (L : Type) [Field L] := (Ideal.span {(X : L⟦X⟧)})^2

def firstOrder : A →ₐ[F] L⟦X⟧ ⧸ square L where
  toFun a := Ideal.Quotient.mk _ (C (x a) + C (u * t.d a) * X)
  map_zero' := by simp
  map_one' := by
    have e : t.d 1 = 0 := by simpa using t.scalar 1
    simp [e]
  map_add' a b := by simp only [map_add, mul_add, add_mul]; abel
  map_mul' a b := by
    rw [← map_mul,Ideal.Quotient.eq, square, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    rw [t.leibniz, map_mul, map_mul, mul_add, map_add, map_mul, map_mul,
      map_mul, map_mul]
    refine ⟨-(C (u * t.d a) * C (u * t.d b)), ?_⟩
    simp only [map_mul]
    ring
  commutes' a := by
    rw [t.scalar,x.commutes,mul_zero,map_zero,zero_mul,add_zero]
    exact (congrArg (Ideal.Quotient.mk (square L)) (PowerSeries.algebraMap_apply
      (R := F) (A := L) (r := a)).symm).trans ((Ideal.Quotient.mkₐ F (square L)).commutes a)

/-- Prescribe the entire first jet, including the chosen coefficient
at the normalized parameter. -/
theorem arc [Algebra.FormallySmooth F A] :
    ∃ a : A →ₐ[F] L⟦X⟧, (∀ b, constantCoeff (a b) = x b) ∧ coeff 1 (a t.parameter) = u := by
  haveI := complete_square (Ideal.span {(X : L⟦X⟧)})
  obtain ⟨a,ha⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (t.firstOrder u)
  have he (b) (n : ℕ) (hn : n < 2) :
      coeff n (a b) = coeff n (C (x b) + C (u * t.d b) * X) := by
    have eq : Ideal.Quotient.mk (square L) (a b) =
        Ideal.Quotient.mk _ (C (x b) + C (u * t.d b) * X) :=
      DFunLike.congr_fun ha b
    rw [Ideal.Quotient.eq, square, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      X_pow_dvd_iff] at eq
    exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (eq n hn))
  refine ⟨a, fun b => ?_, ?_⟩
  · simpa only [coeff_zero_eq_constantCoeff_apply,map_add,map_mul,constantCoeff_X,
      constantCoeff_C,mul_zero,add_zero] using he b 0 (by decide)
  · rw [he _ _ (by decide), t.vanishes,t.normalized,map_zero,zero_add,mul_one,
      coeff_succ_mul_X,coeff_zero_C]

include t in
theorem many [Algebra.FormallySmooth F A] :
    ∃ a : L → (A →ₐ[F] L⟦X⟧), Function.Injective a ∧
      ∀ u b, constantCoeff (a u b) = x b := by
  choose a ha he using fun u => t.arc u
  refine ⟨a, fun u v h => ?_, ha⟩
  exact (he u).symm.trans ((congrArg (fun r : A →ₐ[F] L⟦X⟧ =>
    coeff 1 (r t.parameter)) h).trans (he v))

end Tangent

end
end ConjectureE.Disc
