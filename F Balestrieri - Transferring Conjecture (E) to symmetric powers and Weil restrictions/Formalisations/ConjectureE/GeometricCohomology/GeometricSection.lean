import ConjectureE.GeometricCohomology.SmoothPencil

/-! # Geometric sections through points of the common curve -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {i : D ⟶ X} {K : Type} [Field K]

/-- A nonempty scheme locally of finite type over a field has a
point over any algebraically closed extension. -/
theorem geometric_point (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [Nonempty X]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] :
    ∃ x : Spec (.of K) ⟶ X, x ≫ p = sp (algebraMap k K) := by
  haveI := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isClosed_univ.isLocallyClosed
  letI := (residueMap p x).toAlgebra
  haveI : Module.Finite k (X.residueField x) := residueMap_finite p ⟨x,hx⟩
  let a : X.residueField x →ₐ[k] K := IsAlgClosed.lift
  refine ⟨sp a.toRingHom ≫ X.fromSpecResidueField x,?_⟩
  have he : X.fromSpecResidueField x ≫ p = sp (residueMap p x) := (Spec.map_preimage _).symm
  rw [Category.assoc,he,sp_comp]
  exact congrArg sp (RingHom.ext fun t => a.commutes t)

end
end ConjectureE.GeometricCohomology
