import Mathlib.RingTheory.Smooth.IntegralClosure

/-! # Lifting generic idempotents of smooth algebras -/

open Polynomial
open scoped TensorProduct
namespace ConjectureE.EtaleFibre
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A B K Ω : Type} [CommRing A] [CommRing B] [Field K] [Field Ω]

theorem artinian_projector [IsArtinianRing A] (x : A →+* Ω) (b : A) (hx : x b = 0) :
    ∃ e : A, IsIdempotentElem e ∧ x e = 1 ∧ ∃ n : ℕ, e * b ^ n = 0 := by
  obtain ⟨n,y,hy⟩ := IsArtinian.exists_pow_succ_smul_dvd b (1 : A)
  simp only [smul_eq_mul,mul_one,pow_succ,mul_assoc] at hy
  have H (k : ℕ) : b ^ n * (b*y) ^ k = b ^ n := by
    induction k with
    | zero => rw [pow_zero,mul_one]
    | succ k ih => rw [pow_succ,← mul_assoc,ih,hy]
  let e := (b*y) ^ (n+1)
  have he : b ^ n * e = b ^ n := H _
  have idm : IsIdempotentElem e := by
    have d : e = b ^ n * (b * y ^ (n+1)) := by
      unfold e
      rw [mul_pow,pow_succ b,mul_assoc]
    change e * e = e
    calc
      _ = b ^ n * e * (b * y ^ (n+1)) := by rw [mul_right_comm (b^n) e,← d]
      _ = _ := by rw [he,← d]
  refine ⟨1-e,idm.one_sub,by simp [e,hx],n,?_⟩
  rw [sub_mul,one_mul,mul_comm e,he,sub_self]

theorem integral_idempotent [Algebra A B] {e : B} (h : IsIdempotentElem e) :
    IsIntegral A e := by
  refine ⟨X * (X-C 1),monic_X.mul (monic_X_sub_C _),?_⟩
  rw [← aeval_def,_root_.map_mul,_root_.map_sub,aeval_X,aeval_C,_root_.map_one,
    mul_sub,show e*e=e from h,mul_one,sub_self]

variable [Algebra A B] [IsIntegrallyClosed A]
    [Algebra A K] [IsFractionRing A K]

/-- Smooth base change for integral closure extends every generic
idempotent. The argument also extends any element integral over B. -/
theorem lift_integral [Algebra.Smooth A B] {e : B ⊗[A] K} (h : IsIntegral B e) :
    ∃ b : B, b ⊗ₜ[A] (1 : K) = e := by
  obtain ⟨v,hv⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := A) (S := B) (B := K)).2 ⟨e,h⟩
  have H (v : B ⊗[A] integralClosure A K) :
      ∃ b : B, b ⊗ₜ[A] (1 : K) = (TensorProduct.toIntegralClosure A B K v).val := by
    induction v with
    | zero => exact ⟨0,by simp⟩
    | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,by rw [TensorProduct.add_tmul,ha,hb,_root_.map_add]; rfl⟩
    | tmul b k =>
      obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (show IsIntegral A k.val from k.property)
      refine ⟨a • b,?_⟩
      change _ = Algebra.TensorProduct.map (AlgHom.id B B) (integralClosure A K).val (b ⊗ₜ[A] k)
      rw [Algebra.TensorProduct.map_tmul,TensorProduct.smul_tmul,Algebra.smul_def,mul_one,ha]
      rfl
  simpa only [hv] using H v

/-- If a section of a finite smooth algebra vanishes at one generic
point, some power vanishes identically on a clopen neighbourhood. -/
theorem clopen_vanishing [IsDomain A] [Algebra.Smooth A B] [Module.Finite A B]
    [Algebra A Ω] (inj : Function.Injective (algebraMap A Ω)) (x : B →ₐ[A] Ω)
    {b : B} (hx : x b = 0) : ∃ e : B, IsIdempotentElem e ∧ x e = 1 ∧ ∃ n : ℕ, e * b ^ n = 0 := by
  let L := FractionRing A
  haveI : IsArtinianRing (L ⊗[A] B) := IsArtinianRing.of_finite L _
  haveI : IsArtinianRing (B ⊗[A] L) := (Algebra.TensorProduct.comm A L B).toRingEquiv.isArtinianRing
  let j : B →ₐ[A] B ⊗[A] L := Algebra.TensorProduct.includeLeft
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeLeft_injective (IsFractionRing.injective A L)
  let k : L →ₐ[A] Ω := IsFractionRing.liftAlgHom (g := Algebra.ofId A Ω) inj
  let y := Algebra.TensorProduct.lift x k (fun _ _ => Commute.all _ _)
  have he (a : B) : y (j a) = x a := by
    rw [show j a = a ⊗ₜ[A] (1 : L) from rfl,Algebra.TensorProduct.lift_tmul,_root_.map_one,mul_one]
  obtain ⟨e,ide,hye,n,hne⟩ :=
    artinian_projector y.toRingHom (j b) ((he b).trans hx)
  obtain ⟨a,ha⟩ := lift_integral (A := A) (integral_idempotent (A := B) ide)
  change j a = e at ha
  subst e
  refine ⟨a,hj ?_,(he a).symm.trans hye,n,hj ?_⟩
  · rw [_root_.map_mul]
    exact ide
  rw [_root_.map_mul,_root_.map_pow,_root_.map_zero,hne]

end
end ConjectureE.EtaleFibre
