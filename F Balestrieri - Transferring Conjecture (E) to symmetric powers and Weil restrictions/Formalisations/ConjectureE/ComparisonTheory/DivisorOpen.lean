import ConjectureE.ComparisonTheory.ReducedGeneric

/-! # Generic étaleness of a reduced affine divisor -/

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

open scoped nonZeroDivisors

theorem shrink_reduced [IsDomain R] [CharZero R] [IsNoetherianRing R]
    [IsAffine X] [IsReduced X] (g : X ⟶ space R) [IsFinite g] :
    ∃ r : R, r ≠ 0 ∧ Etale (pullback.snd g (spec (algebraMap R (Localization.Away r)))) := by
  let A := Γ(X,⊤)
  let f := (Spec.preimage (X.isoSpec.inv ≫ g)).hom
  letI : Algebra R A := f.toAlgebra
  have e : spec (algebraMap R A) = X.isoSpec.inv ≫ g := Spec.map_preimage _
  haveI : Module.Finite R A := (IsFinite.SpecMap_iff
    (CommRingCat.ofHom (algebraMap R A))).mp (by
      rw [show Spec.map _ = X.isoSpec.inv ≫ g from e];infer_instance)
  obtain ⟨r,hr,h⟩ := finite_open R A
  let E := Localization.Away r
  let D := Localization.Away (algebraMap R A r)
  let a := spec (algebraMap A D)
  let j := spec (algebraMap R E)
  have he : a ≫ X.isoSpec.inv ≫ g = spec (algebraMap R D) := by
    rw [← e,spec_comp,← IsScalarTower.algebraMap_eq]
  haveI : Etale ((a ≫ X.isoSpec.inv) ≫ g) := by
    rw [Category.assoc,he]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr h)

  let w := pullback.fst g j
  let t := pullback.snd g j
  have hh : w ≫ g = t ≫ j := pullback.condition
  have hi : Set.range (w ≫ X.isoSpec.hom) ⊆ Set.range a := by
    rintro _ ⟨x,rfl⟩
    change (w ≫ X.isoSpec.hom) x ∈ Set.range (PrimeSpectrum.comap (algebraMap A D))
    rw [PrimeSpectrum.localization_away_comap_range D (algebraMap R A r)]
    have hu : (w ≫ X.isoSpec.hom ≫ spec (algebraMap R A)) x ∈
        Set.range (PrimeSpectrum.comap (algebraMap R E)) := by
      rw [e,Iso.hom_inv_id_assoc,hh]
      exact ⟨t x,rfl⟩
    rw [PrimeSpectrum.localization_away_comap_range E r,← Category.assoc] at hu
    exact hu
  let l := IsOpenImmersion.lift a (w ≫ X.isoSpec.hom) hi
  have he' : l ≫ a = w ≫ X.isoSpec.hom := IsOpenImmersion.lift_fac ..
  haveI : Etale (t ≫ j) := by
    have e' : l ≫ (a ≫ X.isoSpec.inv) ≫ g = t ≫ j := by
      rw [Category.assoc,← Category.assoc l,he',Category.assoc,Iso.hom_inv_id_assoc,hh]
    rw [← e']
    haveI : IsOpenImmersion l := by
      haveI : IsOpenImmersion (l ≫ a) := by rw [he']; infer_instance
      exact IsOpenImmersion.of_comp l a
    infer_instance
  exact ⟨r,hr,Etale.of_comp t j⟩

end
end ConjectureE.ComparisonTheory.Curves
