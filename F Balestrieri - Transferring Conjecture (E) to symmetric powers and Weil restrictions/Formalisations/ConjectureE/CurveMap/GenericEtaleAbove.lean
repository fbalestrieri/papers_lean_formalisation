import ConjectureE.CurveMap.EtaleAbove
import ConjectureE.NormalOpen.GenericNormalization

/-! # Every dominant finite map of integral varieties is generically étale in characteristic zero -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ChowFiniteOrder
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {X Y Z T : Scheme.{0}} {k : Type} [Field k]

variable [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] [IsFinite f]
  [CharZero k] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]

include p in
theorem generic_etale_source :
    ∃ (T : Scheme.{0}) (j : T ⟶ X), Nonempty T ∧ IsOpenImmersion j ∧ Etale (j ≫ f) := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint Y ∈ (⊤ : Y.Opens) from trivial)
  let V := f ⁻¹ᵁ U
  have hv := hU.preimage f
  haveI : Nonempty U := ⟨_,hx⟩
  haveI : Nonempty V := ⟨genericPoint X,show f (genericPoint X) ∈ U from by
    rwa [generic_image f]⟩
  let A := Γ(Y,U)
  let B := Γ(X,V)
  let K := Y.functionField
  let F := X.functionField
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  letI : Algebra A B := (f.app U).hom.toAlgebra
  haveI : Module.Finite A B := f.finite_app U hU
  haveI : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI := functionField_isFractionRing_of_isAffineOpen Y U hU
  haveI := functionField_isFractionRing_of_isAffineOpen X V hv
  letI : Algebra K F := (pull f).toAlgebra
  haveI := finite_pull f
  letI : Algebra A F := Algebra.compHom F (algebraMap A B)
  haveI : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A K F := IsScalarTower.of_algebraMap_eq fun a => (pull_section f U a).symm
  let c : k →+* K := (p.stalkMap (genericPoint Y)).hom.comp
    (StructureSheaf.toStalk k (p (genericPoint Y))).hom
  haveI : CharZero K := charZero_of_injective_ringHom c.injective
  obtain ⟨b,hb,het⟩ := NormalOpen.generically_etale (R := A) (B := B) K F
  let C := Localization.Away b
  let g := Spec.map (CommRingCat.ofHom (algebraMap B C))
  haveI : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C
    (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  refine ⟨_,g ≫ hv.fromSpec,inferInstance,inferInstance,?_⟩
  have he : Spec.map (f.app U) ≫ hU.fromSpec = hv.fromSpec ≫ f := by
    rw [Scheme.Hom.app_eq_appLE]
    exact IsAffineOpen.SpecMap_appLE_fromSpec _ _ _ _
  haveI : Etale (g ≫ Spec.map (f.app U)) := by
    unfold g
    rw [← Spec.map_comp,HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr het
  rw [Category.assoc,← he,← Category.assoc]
  infer_instance

include p in
theorem generic_etale_above : EtaleAbove f (genericPoint Y) := by
  obtain ⟨T,j,_,_,_⟩ := generic_etale_source f p
  haveI := isIntegral_of_isOpenImmersion j
  let U : Y.Opens := ⟨(f '' (Set.range j)ᶜ)ᶜ,
    (f.isClosedMap _ j.isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl⟩
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  have hx : genericPoint Y ∈ U := by
    rintro ⟨x,hx,he⟩
    exact hx ⟨genericPoint T,(genericPoint_eq_of_isOpenImmersion j).trans (generic_sole f he).symm⟩
  let s := (f ⁻¹ᵁ U).ι
  have hs : Set.range s ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    by_contra he
    exact (show f (s x) ∈ U from x.property) ⟨_,he,rfl⟩
  let v := IsOpenImmersion.lift j s hs
  haveI : Etale ((f ∣_ U) ≫ U.ι) := by
    rw [(isPullback_morphismRestrict f U).w,← show v ≫ j = (f ⁻¹ᵁ U).ι from IsOpenImmersion.lift_fac ..,
      Category.assoc]
    infer_instance
  haveI := Etale.of_comp (f ∣_ U) U.ι
  exact etale_above_of_square (isPullback_morphismRestrict f U).flip ⟨_,hx⟩

end
end ConjectureE.CurveMap
