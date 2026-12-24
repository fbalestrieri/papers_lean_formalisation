import ConjectureE.GeometricCohomology.Jets.ClosedEmbedding
import ConjectureE.Hypersurface.MovingPencil

/-! # Complex points of a scheme-theoretic fibre -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
namespace Analytification
variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open CategoryTheory.Limits

namespace Fibres

variable {q : Y ⟶ Spec CField} (f : X ⟶ Y) (x : Pt q)

abbrev structureMap := pullback.snd f (morphism x)
abbrev inclusion := pullback.fst f (morphism x)
abbrev fibre := {z : Pt (f ≫ q) // overMap f rfl z = x}

theorem point_section : morphism x ≫ q = 𝟙 _ :=
  (pt_over x).trans sp_id

theorem over_eq : inclusion f x ≫ f ≫ q = structureMap f x := by
  rw [← Category.assoc,pullback.condition,Category.assoc,point_section,Category.comp_id]

def toFibre (z : Pt (structureMap f x)) : fibre f x :=
  ⟨overMap (inclusion f x) (over_eq f x) z,Subtype.ext (by
    change (morphism z ≫ inclusion f x) ≫ f = morphism x
    rw [Category.assoc,pullback.condition,← Category.assoc,point_section,Category.id_comp])⟩

theorem toFibre_embedding : IsEmbedding (toFibre f x) := by
  haveI := isClosedImmersion_of_comp_eq_id q (morphism x) (point_section x)
  exact IsEmbedding.of_comp ((overMap_continuous _ (over_eq f x)).subtype_mk _)
    continuous_subtype_val (closed_embedding_over (inclusion f x) (over_eq f x)).isEmbedding

theorem toFibre_surjective : Function.Surjective (toFibre f x) := by
  rintro ⟨z,hz⟩
  have he : morphism z ≫ f = morphism x := congrArg morphism hz
  let y := pullback.lift (morphism z) (𝟙 _) (he.trans (Category.id_comp _).symm)
  have hy : y ≫ structureMap f x = 𝟙 _ := pullback.lift_snd ..
  refine ⟨⟨y,?_⟩,Subtype.ext (Subtype.ext (pullback.lift_fst ..))⟩
  exact hy.trans sp_id.symm

def homeo : Pt (structureMap f x) ≃ₜ fibre f x :=
  (toFibre_embedding f x).toHomeomorphOfSurjective (toFibre_surjective f x)

end Fibres

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
