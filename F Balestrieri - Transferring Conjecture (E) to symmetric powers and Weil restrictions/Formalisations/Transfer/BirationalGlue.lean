import Transfer.BirationalPrincipalize

/-! # Gluing a rational point regular at every local ring -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
open scoped Polynomial
namespace ConjectureE.Transfer.Birational
open GeometricModels.Modification ZeroCycle Family Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k K : Type} [Field k] [Field K]

open Scheme.IdealSheafData
open Scheme.BlowUpSequence

open TopologicalSpace CurveMap ChowFiniteOrder ProjectiveSpace

open Scheme
variable [AlgebraicGeometry.IsIntegral X]

/-- The extension from a stalk agrees at the generic point after
specialization into that stalk. -/
theorem partial_at_generic (u : X.PartialMap Y) (x : X) (hx : x ∈ u.domain) :
    u.fromFunctionField =
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
        u.fromSpecStalkOfMem hx := by
  let h : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have he (hη : genericPoint X ∈ u.domain) :
      u.domain.fromSpecStalkOfMem _ hη =
        Spec.map (X.presheaf.stalkSpecializes h) ≫ u.domain.fromSpecStalkOfMem _ hx := by
    rw [← cancel_mono u.domain.ι,Category.assoc,Opens.fromSpecStalkOfMem_ι,
      Opens.fromSpecStalkOfMem_ι,SpecMap_stalkSpecializes_fromSpecStalk]
  unfold PartialMap.fromFunctionField PartialMap.fromSpecStalkOfMem
  rw [he,Category.assoc]
  rfl

/-- A rational map into a separated variety which extends to every local
ring is a morphism. -/
theorem extend (p : X ⟶ space k) (q : Y ⟶ space k) [LocallyOfFiniteType q]
    [Y.IsSeparated] (a : Spec X.functionField ⟶ Y)
    (ha : a ≫ q = genericMorphism X ≫ p)
    (h : ∀ x : X, ∃ t : Spec (X.presheaf.stalk x) ⟶ Y,
      t ≫ q = X.fromSpecStalk x ≫ p ∧
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ t = a) :
    ∃ b : X ⟶ Y, b ≫ q = p ∧ genericMorphism X ≫ b = a := by
  let r := RationalMap.ofFunctionField p q a ha
  have hr : r.fromFunctionField = a := RationalMap.fromFunctionField_ofFunctionField ..
  have hd (x : X) : x ∈ r.domain := by
    obtain ⟨t,ht,he⟩ := h x
    let u := PartialMap.ofFromSpecStalk p q t ht
    have hu : x ∈ u.domain := PartialMap.mem_domain_ofFromSpecStalk p q t ht
    refine RationalMap.mem_domain.mpr ⟨u,hu,RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
    rw [hr,RationalMap.fromFunctionField_toRationalMap,partial_at_generic u x hu]
    exact (congrArg (_ ≫ ·) (PartialMap.fromSpecStalkOfMem_ofFromSpecStalk p q t ht)).trans he
  let u := r.toPartialMap
  have hι : Set.range (𝟙 X) ⊆ Set.range u.domain.ι := by
    rw [Opens.range_ι]
    exact fun x _ => hd x
  let j := IsOpenImmersion.lift u.domain.ι (𝟙 X) hι
  have ej : j ≫ u.domain.ι = 𝟙 X := IsOpenImmersion.lift_fac ..
  have he : genericMorphism X ≫ j = u.domain.fromSpecStalkOfMem _ (hd (genericPoint X)) := by
    rw [← cancel_mono u.domain.ι,Category.assoc,ej,Category.comp_id,Opens.fromSpecStalkOfMem_ι]
  have hb : genericMorphism X ≫ (j ≫ u.hom) = a := by
    rw [← Category.assoc,he]
    change u.fromFunctionField = a
    rw [← RationalMap.fromFunctionField_toRationalMap]
    exact (congrArg (·.fromFunctionField) r.toRationalMap_toPartialMap).trans hr
  haveI := generic_dominant X
  refine ⟨j ≫ u.hom,ext_of_isDominant (genericMorphism X) ?_,hb⟩
  rw [← Category.assoc,hb,ha]

/-- A morphism which generically lies in a closed subvariety factors through it. -/
theorem factor_closed (j : S ⟶ Y) [IsClosedImmersion j] (v : X ⟶ Y)
    (b : Spec X.functionField ⟶ S) (h : genericMorphism X ≫ v = b ≫ j) :
    ∃ w, w ≫ j = v ∧ genericMorphism X ≫ w = b := by
  haveI := generic_dominant X
  haveI := IsSchemeTheoreticallyDominant.of_isDominant (genericMorphism X)
  have he : j.ker ≤ v.ker := by
    have h' := Scheme.Hom.le_ker_comp b j
    rwa [← h,Scheme.Hom.ker_comp,(genericMorphism X).ker_eq_bot,map_bot] at h'
  let w := IsClosedImmersion.lift j v he
  have hw : w ≫ j = v := IsClosedImmersion.lift_fac ..
  exact ⟨w,hw,by rw [← cancel_mono j,Category.assoc,hw,h]⟩

end
end ConjectureE.Transfer.Birational
