import ConjectureE.LocalPoints.CurveDerivation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.Basic

/-! # Constants of the fraction field of a geometrically integral domain -/

open Filter Polynomial
open scoped TensorProduct
namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
variable {L K : Type} [Field L] [CharZero L] [Field K] [CharZero K]

theorem algebraic_image (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra K L]
    {a : L} (ha : IsAlgebraic ℚ a) : ∃ t : K, algebraMap K L t = a := by
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun t => by simp
  have h := ha.tower_top K
  haveI := IntermediateField.adjoin.finiteDimensional h.isIntegral
  have H := IntermediateField.mem_adjoin_simple_self K a
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin K {a}),IntermediateField.mem_bot] at H
  exact H

omit [IsDomain A] in
theorem scalar_ratio {u v : A} (hv : v ≠ 0) {t : K}
    (h : (1:K) ⊗ₜ[ℚ] u = t ⊗ₜ[ℚ] v) : ∃ q : ℚ, (q : K) = t := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ hv
  have H := congrArg (TensorProduct.map (LinearMap.id : K →ₗ[ℚ] K) l) h
  rw [TensorProduct.map_tmul,TensorProduct.map_tmul,hl] at H
  have e := congrArg (TensorProduct.rid ℚ K) H
  rw [TensorProduct.rid_tmul,TensorProduct.rid_tmul,LinearMap.id_apply,
    LinearMap.id_apply,one_smul,Algebra.smul_def,mul_one] at e
  exact ⟨l u,e⟩

/-- Detect rationality after extending the affine domain to the
algebraic closure. Apply a dual vector to the numerator and denominator
of a fraction to recover the rational scalar. -/
theorem ground_constants (A : Type) [CommRing A] [IsDomain A] [Algebra ℚ A]
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [IsDomain (K ⊗[ℚ] A)]
    [Algebra A L] [IsFractionRing A L] : Plane.GroundConstants L := by
  let T := K ⊗[ℚ] A
  let E := FractionRing T
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let j : A →+* T := Algebra.TensorProduct.includeRight.toRingHom
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeRight_injective (algebraMap ℚ K).injective
  let f := (algebraMap T E).comp j
  have hf : Function.Injective f := (IsFractionRing.injective T E).comp hj
  let g : L →+* E := IsFractionRing.lift hf
  let h : L →ₐ[ℚ] E := ⟨g,by intro q; simp⟩
  intro a ha
  obtain ⟨t,ht⟩ := algebraic_image K (ha.algHom h)
  obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective A a
  have hv' := nonZeroDivisors.ne_zero hv
  have eq : f u = algebraMap K E t * f v := by
    have H := congrArg g ((div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hv')).mp he)
    dsimp only [g] at H
    rw [map_mul,IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap] at H
    rw [ht]
    exact H
  have H : (1:K) ⊗ₜ[ℚ] u = t ⊗ₜ[ℚ] v := by
    apply IsFractionRing.injective T E
    change f u = _
    rw [eq,IsScalarTower.algebraMap_apply K T E]
    change _ * algebraMap T E (j v) = _
    rw [← map_mul]
    change algebraMap T E ((t ⊗ₜ[ℚ] (1:A)) * ((1:K) ⊗ₜ[ℚ] v)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  obtain ⟨q,hq⟩ := scalar_ratio hv' H
  refine ⟨q,h.injective ?_⟩
  change h (q:L) = h a
  rw [← ht,← hq,map_ratCast,map_ratCast]

end
end ConjectureE.LocalPoints
