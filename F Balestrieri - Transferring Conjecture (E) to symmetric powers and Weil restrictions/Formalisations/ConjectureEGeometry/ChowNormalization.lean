import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Finiteness

/-! # Finiteness of affine normalization

A finite type integral algebra over a characteristic-zero field has finite
normalization. A Noether normalization reduces this assertion to finiteness
of the integral closure of a polynomial ring in a finite separable extension
of its fraction field.
-/

namespace ConjectureEGeometry.ChowFiniteOrder
open scoped nonZeroDivisors
noncomputable section
universe u v
variable (k : Type u) [Field k] [ck : CharZero k] (A : Type v) [CommRing A] [IsDomain A]
  [Algebra k A] [ft : Algebra.FiniteType k A]

include k ck ft in
theorem normalization_finite : Module.Finite A (integralClosure A (FractionRing A)) := by
  obtain ⟨n,g,hg,fg⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let K := FractionRing R
  let L := FractionRing A
  let N := integralClosure A L
  letI : Algebra R A := g.toRingHom.toAlgebra
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  haveI : Module.Finite R A := fg
  letI : Algebra K L := FractionRing.liftAlgebra R L
  haveI : FiniteDimensional K L := Module.Finite.of_isLocalization R A R⁰
  letI : Algebra R N := ((algebraMap A N).comp g.toRingHom).toAlgebra
  haveI : IsScalarTower R A N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R N L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsIntegralClosure N R L := by
    refine ⟨Subtype.val_injective, fun {x} => ⟨fun hx => ⟨⟨x,hx.tower_top⟩,rfl⟩,?_⟩⟩
    rintro ⟨x,rfl⟩
    exact isIntegral_trans _ x.property
  haveI : Module.Finite R N := IsIntegralClosure.finite R K L N
  exact Module.Finite.of_restrictScalars_finite R A N

end
end ConjectureEGeometry.ChowFiniteOrder
