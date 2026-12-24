import ConjectureE.SymmetricModels.DiscTrait

/-! # Two successive traits and the scalar square roots of their generic fields -/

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

abbrev SeriesField (F : Type) [Field F] := FractionRing F⟦X⟧

def Constants (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (a : k) (b : F), b^2 = algebraMap k F a → ∃ t : k, algebraMap k F t = b

theorem series_constants (h : Constants k F) : Constants k (SeriesField F) := by
  intro a b hb
  rw [IsScalarTower.algebraMap_apply k F⟦X⟧ (SeriesField F)] at hb
  have hi : _root_.IsIntegral F⟦X⟧ b :=
    .of_pow (show 0 < 2 by decide) (by rw [hb]; exact isIntegral_algebraMap)
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [← map_pow] at hb
  have H := IsFractionRing.injective F⟦X⟧ (SeriesField F) hb
  have e := congrArg (constantCoeff (R := F)) H
  rw [map_pow,PowerSeries.algebraMap_apply,constantCoeff_C] at e
  obtain ⟨t,ht⟩ := h a _ e
  have hsq : y^2 = algebraMap k F⟦X⟧ t ^ 2 := by
    rw [H,← map_pow]
    have hta : a = t^2 := by
      apply (algebraMap k F).injective
      rw [map_pow,ht,e]
    rw [hta]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with htb|htb
  · exact ⟨t,by rw [htb,IsScalarTower.algebraMap_apply k F⟦X⟧ (SeriesField F)]⟩
  exact ⟨-t,by rw [htb,IsScalarTower.algebraMap_apply k F⟦X⟧ (SeriesField F),map_neg]⟩

def reduce (k F : Type) [Field k] [Field F] [Algebra k F] : F⟦X⟧ →ₐ[k] F where
  __ := constantCoeff
  commutes' a := by rw [PowerSeries.algebraMap_apply]; exact constantCoeff_C _

def const (k F : Type) [Field k] [Field F] [Algebra k F] : F →ₐ[k] F⟦X⟧ where
  __ := C
  commutes' a := by rw [PowerSeries.algebraMap_apply]; rfl

def move (τ : Gal(F/k)) (h : ∀ a, τ (τ a) = a) : F⟦X⟧ ≃ₐ[k] F⟦X⟧ where
  __ := PowerSeries.map τ.toAlgHom.toRingHom
  invFun := PowerSeries.map τ.toAlgHom.toRingHom
  left_inv a := by
    ext n
    change coeff n (PowerSeries.map _ (PowerSeries.map _ a)) = _
    rw [coeff_map,coeff_map]
    exact h _
  right_inv a := by
    ext n
    change coeff n (PowerSeries.map _ (PowerSeries.map _ a)) = _
    rw [coeff_map,coeff_map]
    exact h _
  commutes' a := by
    change PowerSeries.map _ _ = _
    rw [PowerSeries.algebraMap_apply,map_C]
    exact congrArg C (τ.commutes a)

theorem move_sign (τ : Gal(F/k)) (a : F⟦X⟧) :
    rescale (-1) (PowerSeries.map τ.toAlgHom.toRingHom a) =
      PowerSeries.map τ.toAlgHom.toRingHom (rescale (-1) a) := by
  ext n
  rw [coeff_rescale,coeff_map,coeff_map,coeff_rescale,map_mul,map_pow,map_neg,map_one]

abbrev turn (k F : Type) [Field k] [Field F] [Algebra k F] : Gal(SeriesField F / k) :=
  extend _ (sign k F)

theorem turn_square (a : SeriesField F) : turn k F (turn k F a) = a :=
  extended_square (sign k F) scale_involution a

abbrev innerSign (k F : Type) [Field k] [Field F] [Algebra k F] :=
  move (turn k F) turn_square

def two (h : Constants k F) : TwoStep k where
  inner := trait k F
  outer := trait k (SeriesField F)
  reduce := reduce k (SeriesField F)
  const := const k (SeriesField F)
  retract := constantCoeff_C
  fixed_const := scale_constant _
  ρ := innerSign k F
  υ := extend (SeriesField (SeriesField F)) (innerSign k F)
  extends_to := fun a => (extend_val _ a).symm
  change a := by
    change constantCoeff (PowerSeries.map (turn k F).toAlgHom.toRingHom (show (SeriesField F)⟦X⟧ from a)) = turn k F (constantCoeff a)
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map]
    rfl
  change_const a := map_C (turn k F).toAlgHom.toRingHom a
  comm := move_sign (turn k F)
  square := (innerSign k F).left_inv
  scalars := series_constants h

end Arcs
end
end ConjectureE.Symmetric
