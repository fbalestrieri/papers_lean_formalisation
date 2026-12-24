import ConjectureE.CurveMap.EtaleCoordinateOrder
import ConjectureE.Implicit.DivisionOrder
import ConjectureE.Disc.FieldLift

/-! # Coefficients at points of the normal completion -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.CurveMap
open Family ZeroCycle PrincipalBaseChange Chow ChowPrincipalNorm ChowFiniteOrder
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Implicit.Deformation
variable {k : Type} [Field k] {U Y : Scheme.{0}}

/-- The residue morphism at a rational point agrees with the point after
composition with the structure morphism. -/
theorem residue_section (p : Y ⟶ Spec (.of k)) [IsSeparated p]
    (x : Spec (.of k) ⟶ Y) (hx : x ≫ p = 𝟙 _) (z : Y)
    (hz : x (specPoint k).val = z) :
    Y.fromSpecResidueField z ≫ p ≫ x = Y.fromSpecResidueField z := by
  obtain ⟨φ,hφ⟩ := Disc.factor_at x z
    ((congrArg x (Subsingleton.elim _ (specPoint k).val)).trans hz)
  haveI : IsDominant (Spec.map φ) := spec_dominant φ.hom.injective
  apply ext_of_isDominant_of_isSeparated p _ (Spec.map φ)
  · rw [← Category.assoc,hφ,← Category.assoc,hx,Category.id_comp]
  rw [Category.assoc,Category.assoc,hx,Category.comp_id]

abbrev genericTo (Y : Scheme.{0}) [IsIntegral Y] (z : Y) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk z) Y.functionField))

theorem genericTo_stalk (Y : Scheme.{0}) [IsIntegral Y] (z : Y) :
    genericTo Y z ≫ Y.fromSpecStalk z = genericMorphism Y :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec Y).specializes trivial)

theorem genericTo_dominant (Y : Scheme.{0}) [IsIntegral Y] (z : Y) : IsDominant (genericTo Y z) :=
  spec_dominant (IsFractionRing.injective _ _)

abbrev atStalk (p : Y ⟶ Spec (.of k)) (z : Y) :=
  (Spec.preimage (Y.fromSpecStalk z ≫ p)).hom

abbrev atGeneric [IsIntegral Y] (p : Y ⟶ Spec (.of k)) :=
  (Spec.preimage (genericMorphism Y ≫ p)).hom

theorem stalk_base [IsIntegral Y] (p : Y ⟶ Spec (.of k)) (z : Y) :
    (algebraMap (Y.presheaf.stalk z) Y.functionField).comp (atStalk p z) = atGeneric p := by
  have h := congrArg Spec.preimage (congrArg (· ≫ p) (genericTo_stalk Y z))
  dsimp only [genericTo] at h
  rw [Category.assoc,Spec.preimage_comp,Spec.preimage_map] at h
  exact CommRingCat.hom_ext_iff.mp h

variable [IsIntegral Y] {S : Type} [CommRing S]

theorem centre_spec (p : Y ⟶ Spec (.of k)) (z : Y)
    (w : Spec Y.functionField ⟶ Spec (.of S)) (x : Spec (.of k) ⟶ Spec (.of S)) :
    Centre (Spec.preimage w).hom (atStalk p z) (Spec.preimage x).hom ↔
      ∃ g : Spec (Y.presheaf.stalk z) ⟶ Spec (.of S), genericTo Y z ≫ g = w ∧
        Spec.map (Y.residue z) ≫ g = Y.fromSpecResidueField z ≫ p ≫ x := by
  constructor
  · rintro ⟨g,hg,h⟩
    refine ⟨Spec.map (CommRingCat.ofHom g),?_,?_⟩
    · rw [genericTo,← Spec.map_comp,← Spec.map_preimage w]
      exact congrArg Spec.map (CommRingCat.hom_ext_iff.mpr hg)
    rw [← Spec.map_comp,Scheme.fromSpecResidueField,Category.assoc,← Category.assoc _ p x,
      ← Spec.map_preimage (Y.fromSpecStalk z ≫ p),← Spec.map_preimage x,
      ← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext_iff.mpr h)
  rintro ⟨g,hg,h⟩
  refine ⟨(Spec.preimage g).hom,?_,?_⟩
  · have h' := congrArg Spec.preimage hg
    rw [genericTo,Spec.preimage_comp,Spec.preimage_map] at h'
    exact CommRingCat.hom_ext_iff.mp h'
  rw [Scheme.fromSpecResidueField,Category.assoc,← Category.assoc _ p x] at h
  have h' := congrArg Spec.preimage h
  rw [Spec.preimage_comp,Spec.preimage_map,Spec.preimage_comp,Spec.preimage_map,
    Spec.preimage_comp] at h'
  exact CommRingCat.hom_ext_iff.mp h'

end
end ConjectureE.CurveMap
