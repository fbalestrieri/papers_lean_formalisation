import ConjectureE.CoverDescent.SmoothPointDomain
import Mathlib.RingTheory.RingHom.Smooth

/-! # A common integral domain for points of the generic fibre -/

open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.CoverDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
variable {K E : Type} [Field K] [Field E]

theorem generic_integral [IsDomain R] [IsDomain A] [Algebra R A] [Algebra R K]
    [IsFractionRing R K] (o : A →ₐ[R] K) : IsDomain (K ⊗[R] A) := by
  letI : Algebra A (K ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  have inj : Function.Injective (algebraMap R A) := by
    intro x y he
    apply IsFractionRing.injective R K
    rw [← o.commutes,← o.commutes,he]
  apply IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Algebra.algebraMapSubmonoid A R⁰)
  exact map_le_nonZeroDivisors_of_injective _ inj le_rfl

/-- At an injective specialization of the base, all the rational points
of a smooth integral chart with a generic section factor through one
domain over the target field. -/
theorem common_domain [IsDomain R] [IsDomain A] [Algebra R K] [IsFractionRing R K]
    (i : R →+* A) (hi : i.Smooth) (o : A →+* K) (ho : o.comp i = algebraMap R K)
    (j : R →+* E) (hj : Function.Injective j) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (u : A →+* D) (e : E →+* D),
      u.comp i = e.comp j ∧ ∀ x : A →+* E, x.comp i = j →
        ∃ v : D →+* E, v.comp u = x ∧ v.comp e = RingHom.id E := by
  letI := i.toAlgebra
  haveI : Algebra.Smooth R A := hi
  let t : A →ₐ[R] K := ⟨o,fun r => DFunLike.congr_fun ho r⟩
  let C := K ⊗[R] A
  haveI : IsDomain C := generic_integral t
  let s : C →ₐ[K] K := Algebra.TensorProduct.lift (AlgHom.id K K) t (fun _ _ => mul_comm ..)
  letI := j.toAlgebra
  letI : Algebra K E := (IsFractionRing.lift hj : K →+* E).toAlgebra
  haveI : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq fun r =>
    (IsFractionRing.lift_algebraMap (K := K) hj r).symm
  let D := E ⊗[K] C
  haveI : IsDomain D := tensor_integral s E
  let v : A →ₐ[R] C := Algebra.TensorProduct.includeRight
  let w : C →ₐ[K] D := Algebra.TensorProduct.includeRight
  refine ⟨D,inferInstance,inferInstance,w.toRingHom.comp v.toRingHom,algebraMap E D,?_,?_⟩
  · ext r
    change w (v (algebraMap R A r)) = algebraMap E D (algebraMap R E r)
    rw [v.commutes,IsScalarTower.algebraMap_apply R K C,w.commutes,
      IsScalarTower.algebraMap_apply R K E,IsScalarTower.algebraMap_apply K E D]
  intro x hx
  let a : A →ₐ[R] E := ⟨x,fun r => DFunLike.congr_fun hx r⟩
  let b : C →ₐ[K] E := Algebra.TensorProduct.lift (Algebra.ofId K E) a (fun _ _ => mul_comm ..)
  let c : D →ₐ[E] E := Algebra.TensorProduct.lift (AlgHom.id E E) b (fun _ _ => mul_comm ..)
  refine ⟨c.toRingHom,?_,?_⟩
  · ext r
    change c ((1:E) ⊗ₜ[K] ((1:K) ⊗ₜ[R] r)) = x r
    have h₁ : ∀ t : C, c ((1:E) ⊗ₜ[K] t) = b t := fun t =>
      (Algebra.TensorProduct.lift_tmul (AlgHom.id E E) b (fun _ _ => mul_comm ..) 1 t).trans
        (one_mul _)
    have h₂ : b ((1:K) ⊗ₜ[R] r) = a r :=
      (Algebra.TensorProduct.lift_tmul (Algebra.ofId K E) a (fun _ _ => mul_comm ..) 1 r).trans
        (by rw [map_one,one_mul])
    exact (h₁ _).trans h₂
  · ext r
    exact c.commutes r

end
end ConjectureE.CoverDescent
