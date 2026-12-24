import ConjectureE.SheafLift.GenericDefect
import ConjectureE.SheafLift.SupportedVanishing

/-! # Injectivity into the function field on smooth integral affine varieties -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] [IsDomain R] {k : Type} [Field k] [CharZero k]
    (p : space R ⟶ space k) [Smooth p]

include p in
theorem affine_generic_injective (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] :
    Function.Injective (brauerPullback (spec (algebraMap R F))) := by
  let i := spec (algebraMap R F)
  haveI : CharZero F := charZero_of_injective_ringHom (Spec.preimage (i ≫ p)).hom.injective
  haveI : IsIntegral (space R) := (affine_isIntegral_iff _).mpr ‹IsDomain R›
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  haveI : IsIntegral (Brauer.topTest (space R)).left := ‹IsIntegral (space R)›
  haveI : IsAffine (Brauer.topTest (space R)).left := inferInstanceAs (IsAffine (Spec (.of R)))
  haveI : IsNoetherianRing Γ(space R,⊤) := Support.noetherian p (Brauer.topTest _)
  haveI : IsIntegrallyClosed Γ(space R,⊤) := Support.normal p (Brauer.topTest _)
  haveI : IsNoetherianRing R := isNoetherianRing_of_ringEquiv _ e
  haveI : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  obtain ⟨a,ha⟩ := represented b.val
  obtain ⟨n,hn,ht⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    ((AddCommGroup.mem_torsion _ _).mp b.property)
  have h0 : cohomologicalPullback i 2 (classOf.{0} a) = 0 := by
    rw [ha]
    exact congrArg Subtype.val hb
  obtain ⟨r,hr,l⟩ := lift_of_generic_zero p h0
  let S := Localization.Away r
  let j := overTop R S
  let u : S →+* F := IsLocalization.Away.lift r (g := algebraMap R F)
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr))
  haveI : Nonempty (test R S).left := ⟨(spec u) (IsLocalRing.closedPoint F)⟩
  haveI : IsOpenImmersion j.left :=
    inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))))
  apply Subtype.ext
  change b.val = 0
  rw [← ha,← cohom_value]
  apply cohom_vanish.mpr
  apply Support.lift_from_open p _ hn _ j
  · rw [res_value]
    exact l
  · rw [cohom_value,ha]
    exact ht

end
end ConjectureE.SheafLift
