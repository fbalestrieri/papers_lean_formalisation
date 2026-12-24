import ConjectureE.ComparisonTheory.PointedStage

/-! # Spreading relative affine charts at a geometric generic point -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Spread
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {Ω : Type} [Field Ω] {X Y S T V W : Scheme.{0}}
    {A B D R E : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing R] [CommRing E]

theorem relative_spectra {A D R : CommRingCat.{0}} (η : space Ω ⟶ Spec R)
    (a : Spec A ⟶ Spec R) (d : Spec D ⟶ space Ω) [LocallyOfFiniteType a] [LocallyOfFiniteType d]
    (i : Spec D ⟶ Spec A) (hi : i ≫ a = d ≫ η) :
    ∃ (F : Stage η) (B : CommRingCat.{0}) (j : Spec D ⟶ Spec B)
      (b : Spec B ⟶ F.base) (r : Spec B ⟶ Spec A), LocallyOfFiniteType b ∧
      IsPullback j d b F.pt ∧ j ≫ r = i ∧ r ≫ a = b ≫ F.down := by
  letI : Algebra R A := (Spec.preimage a).hom.toAlgebra
  letI : Algebra R Ω := (Spec.preimage η).hom.toAlgebra
  letI : Algebra Ω D := (Spec.preimage d).hom.toAlgebra
  haveI : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := Spec.preimage a)).mp
      (by rw [Spec.map_preimage]; infer_instance))
  haveI : Algebra.FiniteType Ω D := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := Spec.preimage d)).mp
      (by rw [Spec.map_preimage]; infer_instance))
  let f := (Spec.preimage i).hom
  have ha : spec (algebraMap R A) = a := Spec.map_preimage _
  have hd : spec (algebraMap Ω D) = d := Spec.map_preimage _
  have hη : spec (algebraMap R Ω) = η := Spec.map_preimage _
  have hf : spec f = i := Spec.map_preimage _
  have he : spec (f.comp (algebraMap R A)) =
      spec ((algebraMap Ω D).comp (algebraMap R Ω)) := by
    rw [← spec_comp,← spec_comp,hf,ha,hd,hη]; exact hi
  have H := relative_ring (R := R) (Ω := Ω) f (congrArg CommRingCat.Hom.hom (Spec.map_injective he))
  rwa [hf,ha,hd,hη] at H

theorem relative_affine [IsAffine S] [IsAffine X] [IsAffine Y] (η : space Ω ⟶ S)
    (a : X ⟶ S) (d : Y ⟶ space Ω) [LocallyOfFiniteType a] [LocallyOfFiniteType d]
    (i : Y ⟶ X) (hi : i ≫ a = d ≫ η) :
    ∃ (F : Stage η) (Z : Scheme.{0}) (_ : IsAffine Z) (j : Y ⟶ Z)
      (b : Z ⟶ F.base) (r : Z ⟶ X), LocallyOfFiniteType b ∧
      IsPullback j d b F.pt ∧ j ≫ r = i ∧ r ≫ a = b ≫ F.down := by
  obtain ⟨F,B,j,b,r,hb,hpb,hj,hr⟩ := relative_spectra (η ≫ S.isoSpec.hom)
    (X.isoSpec.inv ≫ a ≫ S.isoSpec.hom) (Y.isoSpec.inv ≫ d)
    (Y.isoSpec.inv ≫ i ≫ X.isoSpec.hom) (by simp [← Category.assoc i a,hi])
  let G : Stage η := {
    base := F.base
    down := F.down ≫ S.isoSpec.inv
    pt := F.pt
    eq := by rw [← Category.assoc,F.eq,Category.assoc,Iso.hom_inv_id,Category.comp_id] }
  refine ⟨G,Spec B,inferInstance,Y.isoSpec.hom ≫ j,b,r ≫ X.isoSpec.inv,hb,?_,?_,?_⟩
  · exact hpb.of_iso Y.isoSpec.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (fst' := Y.isoSpec.hom ≫ j) (snd' := d) (f' := b) (g' := F.pt)
      (by simp) (by simp) (by simp) (by simp)
  · rw [Category.assoc,← Category.assoc j,hj]
    simp
  · simpa [G] using congrArg (· ≫ S.isoSpec.inv) hr

end
end ConjectureE.SheafLift.Spread
