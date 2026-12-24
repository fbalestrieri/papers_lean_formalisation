import ConjectureE.SpreadCover.CompletionLocus

/-! # Étale locus above an affine localization -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Spread
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {Ω : Type} [Field Ω] {X Y S T V W : Scheme.{0}}
    {A B D R E : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing R] [CommRing E]

open SpreadCover CurveMap
open scoped nonZeroDivisors

theorem generic_factor [IsAffine S] [IsIntegral S] (η : space Ω ⟶ S) [IsDominant η] :
    ∃ (K : Type) (_ : Field K) (j : space K ⟶ S) (v : space Ω ⟶ space K),
      v ≫ j = η ∧ Localized j.appTop := by
  let R := Γ(S,⊤)
  let K := FractionRing R
  let c := η.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom
  haveI := IsSchemeTheoreticallyDominant.of_isDominant η
  have hi : Function.Injective c.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of Ω)).hom).1.comp (η.app_injective ⊤)
  let f := algebraMap R K
  let p := spec f
  let j := p ≫ S.isoSpec.inv
  let v := spec (IsFractionRing.lift (K := K) hi)
  have he : v ≫ p = Spec.map c := by
    rw [show v ≫ p = _ from spec_comp _ _]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (IsFractionRing.lift_algebraMap hi)))
  refine ⟨K,inferInstance,j,v,?_,?_⟩
  · rw [show j = _ ≫ _ from rfl,← Category.assoc,he,show c = _ ≫ _ from rfl,
      Spec.map_comp,Category.assoc,Scheme.isoSpec_inv_naturality]
    have H : Spec.map (Scheme.ΓSpecIso (.of Ω)).hom = (space Ω).isoSpec.hom := by
      exact AlgebraicGeometry.SpecMap_ΓSpecIso_hom _
    rw [H,Iso.hom_inv_id_assoc]
  · have loc : Localized p.appTop := Localized.spec ⟨R⁰,by
      change @IsLocalization R _ R⁰ K _ (algebraMap R K).toAlgebra
      rw [toAlgebra_algebraMap]
      infer_instance⟩
    apply loc.iso (u := S.isoSpec.hom.appTop) (w := 𝟙 _)
    rw [Category.comp_id,← Scheme.Hom.comp_appTop,show j = _ ≫ _ from rfl,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem in_locus {A B : CommRingCat.{0}} (f : A ⟶ B) [IsNoetherianRing A]
    (hf : f.hom.FiniteType) (x : PrimeSpectrum B)
    (h : letI := f.hom.toAlgebra; Algebra.IsEtaleAt A x.asIdeal) :
    x ∈ locus (Spec.map f) := by
  letI := f.hom.toAlgebra
  haveI : Algebra.FiniteType A B := RingHom.finiteType_algebraMap.mp hf
  haveI : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.IsEtaleAt A x.asIdeal := h
  obtain ⟨b,hb,he⟩ := Algebra.exists_etale_of_isEtaleAt (R := A) x.asIdeal
  let Z := Localization.Away b
  let j := spec (algebraMap B Z)
  refine ⟨_,j,inferInstance,?_,?_⟩
  · have eq : j ≫ Spec.map f = spec (algebraMap A Z) := by rw [spec,← Spec.map_comp]; rfl
    rw [eq]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr he)
  · change x ∈ Set.range (PrimeSpectrum.comap (algebraMap B Z))
    rw [PrimeSpectrum.localization_away_comap_range Z b]
    exact hb

theorem etale_localized {A B C D : CommRingCat.{0}} {f : A ⟶ B} {g : C ⟶ D}
    {i : B ⟶ D} {j : A ⟶ C} (sq : IsPushout f j i g)
    (l : Localized j) (h : g.hom.Etale) (z : PrimeSpectrum D) :
    letI := f.hom.toAlgebra
    Algebra.IsEtaleAt A ((PrimeSpectrum.comap i.hom z).asIdeal) := by
  obtain ⟨M,loc⟩ := l
  letI := f.hom.toAlgebra
  letI := j.hom.toAlgebra
  letI := i.hom.toAlgebra
  letI := g.hom.toAlgebra
  letI := (j ≫ g).hom.toAlgebra
  haveI : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower A B D :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w.symm)
  haveI : IsLocalization M C := loc
  haveI : IsLocalization (M.map f.hom) D := loc_pushout sq M loc
  haveI : Algebra.FormallyEtale A C := Algebra.FormallyEtale.of_isLocalization M
  haveI : Algebra.Etale C D := RingHom.etale_algebraMap.mp h
  haveI : Algebra.FormallyEtale A D := Algebra.FormallyEtale.comp A C D
  exact SpreadCover.etale_at_of_localization (A := A) (D := B) (B := D) (M.map f.hom) z

end
end ConjectureE.SheafLift.Spread
