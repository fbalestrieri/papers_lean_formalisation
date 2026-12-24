import ConjectureE.BrauerGeometry.TraceTraits

/-! # The sign involution on a Henselian power series trait -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open BrauerGeometry.Trace
open scoped PowerSeries
namespace Arcs
variable {F : Type} [Field F] [Algebra k F]

open PowerSeries

theorem henselian (F : Type) [Field F] : HenselianLocalRing F⟦X⟧ := by
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal F⟦X⟧) F⟦X⟧ := by
    rw [maximalIdeal_eq_span_X]
    infer_instance
  exact { is_henselian := fun f hf a h e =>
    HenselianRing.is_henselian f hf a h (e.map (Ideal.Quotient.mk _)) }

theorem scale_constant (c v : F) : rescale c (C v) = C v := by
  ext n
  by_cases hn : n = 0
  · simp [hn,coeff_rescale]
  simp [coeff_rescale,coeff_C,hn]

theorem scale_involution (a : F⟦X⟧) : rescale (-1) (rescale (-1) a) = a := by
  rw [rescale_rescale,neg_mul_neg,mul_one,rescale_one]
  rfl

def sign (k F : Type) [Field k] [Field F] [Algebra k F] : F⟦X⟧ ≃ₐ[k] F⟦X⟧ where
  __ := rescale (-1)
  invFun := rescale (-1)
  left_inv := scale_involution
  right_inv := scale_involution
  commutes' a := by
    rw [PowerSeries.algebraMap_apply]
    exact scale_constant _ _

theorem fixed_residue (a : F⟦X⟧) :
    IsLocalRing.residue _ (rescale (-1) a) = IsLocalRing.residue _ a := by
  rw [← sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff]
  change ¬ IsUnit _
  rw [isUnit_iff_constantCoeff,map_sub,
    ←coeff_zero_eq_constantCoeff_apply,coeff_rescale]
  simp

section Fraction
variable [Algebra k R] [Algebra k E] [Algebra R E] [IsFractionRing R E]
  [IsScalarTower k R E]

def extend (E : Type) [Field E] [Algebra k E] [Algebra R E] [IsFractionRing R E]
    [IsScalarTower k R E] (σ : R ≃ₐ[k] R) : E ≃ₐ[k] E :=
  AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv σ.toRingEquiv) fun a => by
    rw [IsScalarTower.algebraMap_apply k R E,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg (algebraMap R E) (σ.commutes a)

theorem extend_val (σ : R ≃ₐ[k] R) (a : R) :
    extend E σ (algebraMap R E a) = algebraMap R E (σ a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap σ.toRingEquiv a

theorem extended_square (σ : R ≃ₐ[k] R) (h : ∀ a, σ (σ a) = a) (a : E) :
    extend E σ (extend E σ a) = a := by
  let f := (extend E σ).toAlgHom.toRingHom
  have he : f.comp f = RingHom.id E := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext b
    change extend E σ (extend E σ (algebraMap R E b)) = algebraMap R E b
    rw [extend_val,extend_val,h]
  exact DFunLike.congr_fun he a

end Fraction

def trait (k F : Type) [Field k] [Field F] [Algebra k F] : Trait k where
  R := F⟦X⟧
  E := FractionRing F⟦X⟧
  hensel := henselian F
  σ := sign k F
  τ := extend _ (sign k F)
  square := scale_involution
  fixed := fixed_residue
  extends_to := fun a => (extend_val _ a).symm

end Arcs
end
end ConjectureE.Symmetric
