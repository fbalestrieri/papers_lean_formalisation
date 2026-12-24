import ConjectureEGeometry.GlobalTransfer

/-! # Norm of the global marked configuration

The finite étale projection on the full glued configuration locus carries
its intrinsic norm on the small étale sheaf of units.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ConjectureEGeometry.ProjectiveQuotient
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
  {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
  {ι : Type} [Fintype ι] [DecidableEq ι] [LocallyOfFiniteType p] (j : ι)

abbrev markedConfigurationMap := projection p (i := i) j ∣_ globalConfiguration p ι

end
end ConjectureEGeometry.ProjectiveQuotient
