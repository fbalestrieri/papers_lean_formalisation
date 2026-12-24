import ConjectureE.GeometricCohomology.VeryGeneral

/-! # Countably many open conditions for a generic projective point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1120000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}

open SmoothDimension Monic.Parameters
open SheafLift SheafLift.Purity SheafLift.RootTrace ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ZeroCycles TopologicalSpace

namespace Jet

open EtaleScheme

variable {r m : ℕ} {D E F U W : Scheme.{0}} {p : X ⟶ Spec (.of ℚ)} {j : X ⟶ Proj (projGrading ℚ n)}

open ConjectureEGeometry ComplexPoints AuxiliaryTopology Analytification
open Topology
namespace VeryGeneral

/-- It suffices to test membership in the principal opens through the point
in a single affine chart, regardless of the residue field of the point. -/
theorem chart_opens [Countable A] (a : Spec (.of A) ⟶ X) [IsOpenImmersion a]
    (x : Spec (.of A)) :
    ∃ (ι : Type) (_ : Countable ι) (V : ι → Set X), (∀ i, IsOpen (V i)) ∧
      (∀ i, a x ∈ V i) ∧ (∀ y : X, (∀ i, y ∈ V i) → y ⤳ a x) := by
  let ι := {f : A // f ∉ x.asIdeal}
  let V : ι → Set X := fun f => Set.range (principal f.val ≫ a)
  have he (f : ι) (z : Spec (.of A)) : a z ∈ V f ↔ f.val ∉ z.asIdeal := by
    rw [← principal_range]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w,a.isOpenEmbedding.injective hw⟩
    · rintro ⟨w,rfl⟩
      exact ⟨w,rfl⟩
  refine ⟨ι,inferInstance,V,fun f => (principal f.val ≫ a).isOpenEmbedding.isOpen_range,
    fun f => (he f x).mpr f.property,?_⟩
  intro y hy
  obtain ⟨w,rfl⟩ := hy ⟨1,Ideal.one_notMem _⟩
  let z := principal (1 : A) w
  have h : z.asIdeal ≤ x.asIdeal := by
    intro f hf
    by_contra hn
    exact (he ⟨f,hn⟩ z).mp (hy ⟨f,hn⟩) hf
  exact ((PrimeSpectrum.le_iff_specializes z x).mp
    ((PrimeSpectrum.asIdeal_le_asIdeal z x).mp h)).map a.continuous

end VeryGeneral

end Jet

end
end ConjectureE.GeometricCohomology
