import ConjectureE.SheafLift.GenericSplitting
import ConjectureE.SheafLift.FieldRestriction

/-! # Generic restriction of a Brauer class on a smooth affine variety -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

open NormalOpen
attribute [local instance] field_etale inverse_left inverse_additive

variable {R : Type} [CommRing R] {F L : Type} [Field F] [Algebra R F]
    [Field L] [Algebra R L] [Algebra F L] [IsScalarTower R F L]
    [FiniteDimensional F L] [IsGalois F L] {r : R} [Algebra.Etale R (chart L r)]
    {a : integers (space R) ⟶ two (gm R)}
    {c : Gal(L/F) → Gal(L/F) → Sec (gm R) (Test L r)}

theorem HasDefect.generic (d : HasDefect (gm R) (onChart r) (value a (Test L r)) c) :
    FieldDefect (cohomologicalPullback (spec (algebraMap R F)) 2 (classOf.{0} a))
      (fun g h => fieldValue (c g h)) := by
  let i := (chart L r).val.toRingHom
  have sq : spec i ≫ (Test L r).hom = (test F L).hom ≫ spec (algebraMap R F) := by
    change _ ≫ spec (algebraMap R (chart L r)) = spec (algebraMap F L) ≫ _
    rw [spec_comp,spec_comp]
    exact congrArg spec (RingHom.ext fun x => IsScalarTower.algebraMap_apply R F L x)
  have he (g : Gal(L/F)) : spec i ≫ (onChart r g).left =
      (onField F L g).left ≫ spec i := by
    change _ ≫ spec (act r g).toRingHom = spec g.toAlgHom.toRingHom ≫ _
    rw [spec_comp,spec_comp]
    rfl
  have hd := d.atPoint (spec (algebraMap R F)) (inverseImageUnits _) (spec i)
    sq (onField F L) he
  refine ⟨value (representative (spec (algebraMap R F)) a) _,?_,?_⟩
  · rw [cohom_value,pull_class]
  rw [res_value]
  have hu (x : Sec (gm R) (Test L r)) :
      pull (spec (algebraMap R F)) (inverseImageUnits _) (spec i) sq x =
        SheafLift.unit F L (fieldValue x) := by
    obtain ⟨u,rfl⟩ := (unit_bijective R _).surjective x
    rw [pull_unit,fieldValue,asUnit_unit]
  simp_rw [hu] at hd
  exact hd

variable [IsDomain R] [IsFractionRing R F]

include F in
theorem principal_cover (L : Type) [Field L] [Algebra R L] [Algebra F L]
    [IsScalarTower R F L] (r : R) (hr : r ≠ 0) :
    ∃ m : Localization.Away r →ₐ[R] chart L r,
      Function.Surjective (PrimeSpectrum.comap m.toRingHom) := by
  let S := Localization.Away r
  haveI := faithful (R := R) F L
  let u := Algebra.ofId R (chart L r)
  have hu : Function.Injective u :=
    fun x y h => FaithfulSMul.algebraMap_injective R L (congrArg Subtype.val h)
  obtain ⟨m,hm,_⟩ := localize_into u r (NormalOpen.unit L r hr) hu
  letI : Algebra S (chart L r) := m.toRingHom.toAlgebra
  haveI : IsScalarTower R S (chart L r) := IsScalarTower.of_algebraMap_eq'
    m.comp_algebraMap.symm
  have hi : Algebra.IsIntegral S (chart L r) := integral_over L r
    (IsLocalization.Away.algebraMap_isUnit r)
  exact ⟨m,surj_of_integral m hm (algebraMap_isIntegral_iff.mpr hi)⟩

variable [IsIntegrallyClosed R] [IsNoetherianRing R] [CharZero F]

theorem lift_of_generic_zero {k : Type} [Field k] (p : space R ⟶ space k) [Smooth p]
    (h0 : cohomologicalPullback (spec (algebraMap R F)) 2 (classOf.{0} a) = 0) :
    ∃ r : R, r ≠ 0 ∧ Lifts (gm R) (value a (test R (Localization.Away r))) := by
  let Ω := AlgebraicClosure F
  haveI : IsGalois F Ω := { }
  obtain ⟨L,r,hr,_,c,d⟩ := chart_defect F Ω a
  obtain ⟨b,hb⟩ := d.generic.zero_iff.mp h0
  obtain ⟨s,hs,h,_,w,hw⟩ := supported_units F b r hr
  obtain ⟨m,hm⟩ := principal_cover (F := F) L s hs
  refine ⟨s,hs,?_⟩
  apply d.descend_chart p m hm (AlgHom.id F L) h (fixes F m).subtype (fun g x => rfl) w
  intro g t
  rw [hw,hw,hw]
  exact hb g.val t.val

end
end ConjectureE.SheafLift
