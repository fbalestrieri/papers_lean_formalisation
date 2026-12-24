import ConjectureE.ComparisonTheory.GenericFinite

/-! # An affine map finite after shrinking the base -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.ComparisonTheory.Curves
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}}
    {A R C : Type} [CommRing A] [CommRing R] [CommRing C] {k : Type} [Field k]
open TopologicalSpace

open scoped TensorProduct nonZeroDivisors

theorem shrink_finite [IsDomain R] [Algebra R A] [Algebra.FiniteType R A]
    [Algebra.IsAlgebraic R A] :
    ∃ r : R, r ≠ 0 ∧ IsFinite (pullback.snd (spec (algebraMap R A))
      (spec (algebraMap R (Localization.Away r)))) := by
  obtain ⟨r,hr,h⟩ := generic_finite (R := R) (A := A)
  let E := Localization.Away r
  haveI : Module.Finite E (E ⊗[R] A) := h E (IsLocalization.Away.algebraMap_isUnit r)
  have he := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R E A)).flip
  haveI : IsFinite (spec (algebraMap E (E ⊗[R] A))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  refine ⟨r,hr,?_⟩
  rw [← he.isoPullback_inv_snd]
  exact inferInstanceAs (IsFinite (he.isoPullback.inv ≫ spec (algebraMap E (E ⊗[R] A))))

theorem etale_finite [IsDomain R] [IsAffine X] (g : X ⟶ space R) [Etale g] :
    ∃ r : R, r ≠ 0 ∧ IsFinite (pullback.snd g (spec (algebraMap R (Localization.Away r)))) := by
  let A := Γ(X,⊤)
  let f := (Spec.preimage (X.isoSpec.inv ≫ g)).hom
  letI : Algebra R A := f.toAlgebra
  have e : spec (algebraMap R A) = X.isoSpec.inv ≫ g := Spec.map_preimage _
  haveI : Algebra.Etale R A := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom (algebraMap R A))).mp
      (by rw [show Spec.map _ = X.isoSpec.inv ≫ g from e];infer_instance))
  haveI := algebraic_of_etale (R := R) (A := A)
  obtain ⟨r,hr,h⟩ := shrink_finite (R := R) (A := A)
  let j := spec (algebraMap R (Localization.Away r))
  let a := pullback.fst g j ≫ X.isoSpec.hom
  have hi : IsPullback a (pullback.snd g j) (spec (algebraMap R A)) j :=
    (IsPullback.of_hasPullback g j).of_iso (Iso.refl _) X.isoSpec
      (Iso.refl _) (Iso.refl _) (by simp [a]) (by simp) (by simp [e]) (by simp)
  refine ⟨r,hr,?_⟩
  rw [← hi.isoPullback_hom_snd]
  infer_instance

end
end ConjectureE.ComparisonTheory.Curves
