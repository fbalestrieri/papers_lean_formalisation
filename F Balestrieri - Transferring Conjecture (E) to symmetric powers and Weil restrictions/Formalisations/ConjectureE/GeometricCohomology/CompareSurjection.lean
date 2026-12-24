import ConjectureE.GeometricCohomology.ComparePush
import ConjectureE.GeometricCohomology.CompareArithmetic
import ConjectureE.GeometricCohomology.Jets.PairBase

/-! # Integrality after base change from an algebraically closed field -/

namespace ConjectureE.GeometricCohomology.Jet.Analytification.Comparison
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open EtaleScheme
open scoped unitInterval

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

variable {U V : Scheme.{0}} {u : U ⟶ Spec CField} {v : V ⟶ Spec CField}
    {x y z : Pt u}

open CategoryTheory.Limits Infinitesimal ConjectureEGeometry.ZeroCycles CurveMap
open EtaleScheme.Comparison ChowFiniteOrder
open scoped TensorProduct

variable {k L M : Type} [Field k] [Field L] [Field M] [IsAlgClosed k]

theorem integral_product (b : Spec (.of M) ⟶ Spec (.of k)) (e : k →+* L) :
    AlgebraicGeometry.IsIntegral (pullback b (spec e)) := by
  letI : Algebra k M := (Spec.preimage b).hom.toAlgebra
  letI : Algebra k L := e.toAlgebra
  haveI := tensor_integral k M L
  haveI : AlgebraicGeometry.IsIntegral (Spec (.of (M ⊗[k] L))) :=
    (affine_isIntegral_iff _).mpr inferInstance
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k M L)
  rw [← Spec.map_preimage b]
  exact AlgebraicGeometry.IsIntegral.of_isIso sq.isoPullback.hom

theorem integral_over [AlgebraicGeometry.IsIntegral X]
    {j : Y ⟶ X} {w : Y ⟶ Spec (.of L)} {b : X ⟶ Spec (.of k)} {e : k →+* L}
    (sq : IsPullback j w b (spec e)) : AlgebraicGeometry.IsIntegral Y := by
  haveI : Flat j := MorphismProperty.of_isPullback sq.flip (inferInstanceAs (Flat (spec e)))
  let d := IsPullback.of_hasPullback (genericMorphism X) j
  haveI := integral_product (M := X.functionField) (genericMorphism X ≫ b) e
  haveI : AlgebraicGeometry.IsIntegral (pullback (genericMorphism X) j) :=
    AlgebraicGeometry.IsIntegral.of_isIso (d.paste_vert sq).isoPullback.inv
  haveI := generic_dominant X
  exact integral_of_flat_pullback d

end
end ConjectureE.GeometricCohomology.Jet.Analytification.Comparison
