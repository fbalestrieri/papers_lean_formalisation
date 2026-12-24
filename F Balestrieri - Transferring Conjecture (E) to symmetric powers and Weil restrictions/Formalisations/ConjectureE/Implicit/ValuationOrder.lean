import ConjectureE.Implicit.DivisionInfinity
import Mathlib.RingTheory.OrderOfVanishing.Basic

/-! # Valuation subrings, regular functions and orders -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
namespace Deformation
namespace LocalOrder
variable (O K : Type) [CommRing O] [IsDomain O] [ValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K]

def ring : ValuationSubring K :=
  ValuationSubring.ofSubring (algebraMap O K).range (ValuationRing.isInteger_or_isInteger O)

def equiv : O ≃+* ring O K :=
  RingEquiv.ofLeftInverse (Function.leftInverse_invFun (IsFractionRing.injective O K))

variable {K}

theorem reinclude (v : ring O K) : algebraMap O K ((equiv O K).symm v) = v :=
  congrArg Subtype.val ((equiv O K).apply_symm_apply v)

theorem lift {S : Type} [CommRing S] (φ : S →+* K) (h : ∀ s, φ s ∈ ring O K) :
    ∃ g : S →+* O, (algebraMap O K).comp g = φ :=
  ⟨(equiv O K).symm.toRingHom.comp (φ.codRestrict (ring O K) h),
    RingHom.ext fun s => reinclude O ⟨_,h s⟩⟩

variable [IsNoetherianRing O] [Ring.KrullDimLE 1 O]

def ord (z : K) := WithZero.log (Ring.ordFrac O z)

omit [ValuationRing O] in
theorem mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : ord O (x*y) = ord O x + ord O y := by
  simp [ord, WithZero.log_mul,hx,hy]

omit [ValuationRing O] in
theorem div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : ord O (x/y) = ord O x - ord O y := by
  simp [ord, WithZero.log_div,hx,hy]

omit [ValuationRing O] in
theorem pow {x : K} (hx : x ≠ 0) (n : ℕ) : ord O (x^n) = (n : ℤ) * ord O x := by
  induction n with
  | zero => simp [ord]
  | succ n ih =>
    rw [pow_succ,mul O (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

omit [ValuationRing O] in
theorem unit (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    (x : O) (hx : IsUnit x) : ord O (algebraMap O K x) = 0 := by
  obtain ⟨u,rfl⟩ := hx
  rw [ord,Ring.ordFrac_eq_ord O u.ne_zero]
  rw [Ring.ordMonoidWithZeroHom_eq_coe O (mem_nonZeroDivisors_iff_ne_zero.mpr u.ne_zero)
    (n := 0) (by simp)]
  rfl

theorem regular {x : K} (hx : Growth.Regular (ring O K) x) : ord O x = 0 := by
  obtain ⟨v,hv,rfl⟩ := hx
  rw [← reinclude O v]
  exact unit O K _ (hv.map (equiv O K).symm)

end LocalOrder

end Deformation
end
end ConjectureE.Implicit
