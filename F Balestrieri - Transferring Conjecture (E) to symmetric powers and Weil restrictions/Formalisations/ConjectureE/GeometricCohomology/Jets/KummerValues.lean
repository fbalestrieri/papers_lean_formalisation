import ConjectureE.GeometricCohomology.Jets.EtaleCovering
import ConjectureE.GeometricCohomology.OpenFirst

/-! # Evaluating differences of Kummer primitives on complex points -/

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

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift ConjectureE.SheafLift.Boundary
open SheafLift.LowDegree
open SheafLift.RootTrace
namespace Kummer
attribute [local instance] inverse_additive inverse_left
variable {n : ℕ} [NeZero n] {ζ : ℂ} {U V W : X.Etale} (p : X ⟶ Spec CField)

def change (a : V ⟶ U) : Pt (V.hom ≫ p) → Pt (U.hom ≫ p) :=
  overMap a.left (by rw [← Category.assoc,MorphismProperty.Over.w])

include p in
theorem integral_test [Smooth p] (V : X.Etale) (t : V.left) :
    ∃ (W : X.Etale) (i : W ⟶ V), IsOpenImmersion i.left ∧
      AlgebraicGeometry.IsIntegral W.left ∧ t ∈ Set.range i.left := by
  haveI := V.prop
  obtain ⟨B,hB,f,hf,w,hw⟩ := integral_chart (V.hom ≫ p) t
  let W : X.Etale := MorphismProperty.Over.mk ⊤ (f ≫ V.hom) (by infer_instance)
  exact ⟨W,MorphismProperty.Over.homMk f rfl,hf,(affine_isIntegral_iff B).mpr hB,w,hw⟩

end Kummer

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
