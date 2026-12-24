import ConjectureE.GeometricCohomology.Jets.PrimitiveOpen

/-! # Characters of a finite domain via its primitive polynomial -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Polynomial
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {A B R : Type}
  [CommRing A] [CommRing B] [CommRing R] {ι : Type} {n m d r : ℕ}

namespace Analytification.Connected

structure Primitive (R A K : Type) [CommRing R] [CommRing A] [Algebra R A] [Field K] where
  y : A
  d : R
  numerator : A → R[X]
  eval : ∀ a, aeval y (numerator a) = d • a
  ne : d ≠ 0
  integral : IsIntegral R y
  sep : ∀ e : R →+* K, e d ≠ 0 → ((minpoly R y).map e).Separable

namespace Primitive
variable [Algebra R A] (T : Primitive R A K)

abbrev P := minpoly R T.y

theorem monic : T.P.Monic := minpoly.monic T.integral

theorem root (e : A →+* K) :
    eval₂ (e.comp (algebraMap R A)) (e T.y) T.P = 0 := by
  rw [← hom_eval₂,← aeval_def,P,minpoly.aeval,_root_.map_zero]

theorem formula (e : A →+* K) (h : e (algebraMap R A T.d) ≠ 0) (a : A) :
    eval₂ (e.comp (algebraMap R A)) (e T.y) (T.numerator a) / e (algebraMap R A T.d) = e a := by
  rw [← hom_eval₂,← aeval_def,T.eval,Algebra.smul_def,_root_.map_mul,mul_div_cancel_left₀ _ h]

variable [IsDomain R] [IsDomain A] [IsIntegrallyClosed R] [Module.IsTorsionFree R A]

theorem prime : Prime T.P := minpoly.prime_of_isIntegrallyClosed T.integral

theorem exists_generator (R A K : Type) [CommRing R] [CommRing A] [Field K]
    [IsDomain R] [IsDomain A] [CharZero R] [IsIntegrallyClosed R]
    [Algebra R A] [FaithfulSMul R A] [Module.IsTorsionFree R A] [Module.Finite R A] :
    Nonempty (Primitive R A K) := by
  obtain ⟨y,d,hd,hu,hs⟩ := generator_open R A K
  choose v hv using hu
  exact ⟨⟨y,d,v,hv,hd,Algebra.IsIntegral.isIntegral _,hs⟩⟩

variable (e : R →+* K) (z : K) (he : e T.d ≠ 0) (hz : eval₂ e z T.P = 0)

include hz in
theorem compatible {u v : R[X]} (h : aeval T.y u = aeval T.y v) :
    eval₂ e z u = eval₂ e z v := by
  obtain ⟨p,hp⟩ := minpoly.isIntegrallyClosed_dvd T.integral
    (show aeval T.y (u-v) = 0 by rw [_root_.map_sub,h,sub_self])
  rw [← sub_eq_zero,← eval₂_sub,hp,eval₂_mul,hz,zero_mul]

include he hz in
def lift : A →+* K where
  toFun a := eval₂ e z (T.numerator a) / e T.d
  map_zero' := by
    have H := T.compatible e z hz (u := T.numerator 0) (v := 0)
      (by rw [T.eval,smul_zero,_root_.map_zero])
    rw [H,eval₂_zero,zero_div]
  map_one' := by
    have H := T.compatible e z hz (u := T.numerator 1) (v := C T.d)
      (by rw [T.eval,Algebra.smul_def,mul_one,aeval_C])
    rw [H,eval₂_C,div_self he]
  map_add' a b := by
    have H := T.compatible e z hz (u := T.numerator (a+b))
      (v := T.numerator a + T.numerator b) (by rw [_root_.map_add,T.eval,T.eval,T.eval,smul_add])
    rw [H,eval₂_add,add_div]
  map_mul' a b := by
    have H := T.compatible e z hz (u := C T.d * T.numerator (a*b))
      (v := T.numerator a * T.numerator b) (by
        rw [_root_.map_mul,_root_.map_mul,aeval_C,T.eval,T.eval,T.eval]
        simp only [Algebra.smul_def]
        ring)
    rw [eval₂_mul,eval₂_C,eval₂_mul] at H
    field_simp
    exact (mul_comm ..).trans H

theorem lift_base (a : R) :
    T.lift e z he hz (algebraMap R A a) = e a := by
  have H := T.compatible e z hz (u := T.numerator (algebraMap R A a))
    (v := C T.d * C a) (by rw [T.eval,Algebra.smul_def,_root_.map_mul,aeval_C,aeval_C])
  change eval₂ e z (T.numerator _) / _ = _
  rw [H,eval₂_mul,eval₂_C,eval₂_C,mul_div_cancel_left₀ _ he]

end Primitive

end Analytification.Connected

end
end ConjectureE.GeometricCohomology.Jet
