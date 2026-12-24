import ConjectureE.ComparisonTheory.TransferPoints
import ConjectureE.ComparisonTheory.TransferFibre

/-! # Complex points of finite morphisms are closed with finite fibres -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ZeroCycles

namespace Transfer

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement Godement.System

variable (f : Y ⟶ X) (p : X ⟶ Spec CField)

theorem closed [IsFinite f] [IsAffine X] [LocallyOfFiniteType p] :
    IsClosedMap (pointsAtMap f p (RingHom.id ℂ)) := by
  let i := X.isoSpec.inv
  letI : Algebra ℂ Γ(X,⊤) := (Spec.preimage (i ≫ p)).hom.toAlgebra
  have hi : i ≫ p = sp (algebraMap ℂ Γ(X,⊤)) := (Spec.map_preimage _).symm
  haveI : LocallyOfFiniteType (sp (algebraMap ℂ Γ(X,⊤))) := by rw [← hi]; infer_instance
  haveI : Algebra.FiniteType ℂ Γ(X,⊤) := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap ℂ Γ(X,⊤)))).mp inferInstance)
  haveI : IsAffine Y := isAffine_of_isAffineHom f
  let j := Y.isoSpec.inv
  obtain ⟨g,hg⟩ := sp_surjective (j ≫ f ≫ X.isoSpec.hom)
  letI : Algebra ℂ Γ(Y,⊤) := (g.comp (algebraMap ℂ Γ(X,⊤))).toAlgebra
  let e : Γ(X,⊤) →ₐ[ℂ] Γ(Y,⊤) := ⟨g,fun _ => rfl⟩
  have he : sp e.toRingHom = j ≫ f ≫ X.isoSpec.hom := hg
  have hE : e.toRingHom.Finite := by
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom e.toRingHom)).mp
    change IsFinite (sp e.toRingHom)
    rw [he]
    infer_instance
  have hw : j ≫ f = sp e.toRingHom ≫ i := by
    rw [he,Category.assoc,Category.assoc,X.isoSpec.hom_inv_id,Category.comp_id]
  have hj : j ≫ f ≫ p = sp (algebraMap ℂ Γ(Y,⊤)) := by
    rw [← Category.assoc,hw,Category.assoc,hi,sp_comp]
    rfl
  have hcomp : pointsAtMap f p (RingHom.id ℂ) ∘ point j hj = point i hi ∘ Covering.restriction e := by
    funext x
    apply Subtype.ext
    change (sp x.toRingHom ≫ j) ≫ f = sp (x.toRingHom.comp e.toRingHom) ≫ i
    rw [Category.assoc,hw,← Category.assoc,sp_comp]
  intro s hs
  have hclosed := ((point_closed i hi).comp (Covering.finite_proper e hE).isClosedMap) _
    (hs.preimage (point_continuous j hj))
  rwa [← hcomp,Set.image_comp,Set.image_preimage_eq _ (point_onto j hj)] at hclosed

theorem finite_map [IsFinite f] [IsAffine X] [LocallyOfFiniteType p] :
    FiniteMap (pointsAtMap f p (RingHom.id ℂ)) :=
  ⟨(pointsAtMap f p _).continuous,closed f p,finite_fibre f p⟩

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
