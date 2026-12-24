import ConjectureE.GeometricCohomology.CompareFundamental

/-! # Path lifting between prescribed points of an integral finite étale cover -/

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

variable [Smooth u]

/-- Transitivity between any two geometric fibres of an integral cover
by joining their prescribed lifts upstairs. -/
theorem along_transitive (C : Cover U) [AlgebraicGeometry.IsIntegral C.X]
    (a : Points C (morphism x)) (b : Points C (morphism y)) :
    ∃ γ : Path x y, along (.mk γ) C a = b := by
  haveI := Connected.path_connected (C.p ≫ u)
  let A := fibre C x a
  let B := fibre C y b
  let L := PathConnectedSpace.somePath A.val B.val
  let γ : Path x y := (L.map (projection u C).continuous).cast A.property.symm B.property.symm
  exact ⟨γ,(along_iff γ C a b).mpr
    ⟨L,L.continuous,rfl,congrArg morphism L.source,congrArg morphism L.target⟩⟩

end
end ConjectureE.GeometricCohomology.Jet.Analytification.Comparison
