import ConjectureE.GeometricCohomology.Jets.Dominant

/-! # No incidence above the common smooth curve -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open MvPolynomial
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {A B R : Type}
  [CommRing A] [CommRing B] [CommRing R] {ι : Type} {n m d r : ℕ}

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectiveSpace
open ConjectureEGeometry.AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)} {i l : Fin (n+1)}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open Hypersurface Monic.Parameters

theorem point_in [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    {W : Set X} (hW : IsLocallyClosed W) (hn : W.Nonempty) :
    ∃ x : Spec (.of k) ⟶ X, x ≫ p = sp (algebraMap k k) ∧ x (IsLocalRing.closedPoint k) ∈ W := by
  haveI := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x,hw,hx⟩ := nonempty_inter_closedPoints hn hW
  letI := (residueMap p x).toAlgebra
  haveI : Module.Finite k (X.residueField x) := residueMap_finite p ⟨x,hx⟩
  let a : X.residueField x →ₐ[k] k := IsAlgClosed.lift
  refine ⟨sp a.toRingHom ≫ X.fromSpecResidueField x,?_,?_⟩
  · have he : X.fromSpecResidueField x ≫ p = sp (residueMap p x) := (Spec.map_preimage _).symm
    rw [Category.assoc,he,sp_comp]
    exact congrArg sp (RingHom.ext fun t => a.commutes t)
  · have hh : (sp a.toRingHom ≫ X.fromSpecResidueField x) (IsLocalRing.closedPoint k) = x :=
      Scheme.fromSpecResidueField_apply (X := X) x (sp a.toRingHom (IsLocalRing.closedPoint k))
    rwa [hh]

end
end ConjectureE.GeometricCohomology.Jet
