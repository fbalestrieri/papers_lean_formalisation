import ConjectureE.GeometricCohomology.Restriction.FreeCokernel
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import ConjectureE.GeometricCohomology.LiftCochain

/-! # Low-degree singular cohomology under the Lefschetz homology hypotheses -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open CategoryTheory.Limits

abbrev integral (X : TopCat.{0}) (n : ℕ) := homology (chains X) n

abbrev onHomology (i : Y ⟶ X) (n : ℕ) : integral Y n →ₗ[ℤ] integral X n :=
  push (Node.Cohomology.push i) n

theorem projective_zero (X : TopCat.{0}) : Module.Projective ℤ (integral X 0) := by
  let e : (chains X).homology 0 ≅ ∐ (fun _ : ZerothHomotopy X => ModuleCat.of ℤ ℤ) :=
    X.singularHomology₀Iso (ModuleCat.of ℤ ℤ)
  haveI : CategoryTheory.Projective (ModuleCat.of ℤ ℤ) :=
    ModuleCat.projective_of_categoryTheory_projective _
  haveI := CategoryTheory.Projective.of_iso (e.symm ≪≫ homologyIso (chains X) 0) inferInstance
  exact ModuleCat.projective_of_module_projective (ModuleCat.of ℤ (integral X 0))

/-- The universal coefficient isomorphism whenever the preceding
integral homology group is projective. -/
def singularUniversal (X : TopCat.{0}) (K : Type) [CommRing K] (n : ℕ)
    [Module.Projective ℤ (integral X n)] :
    Singular X K (n+1) ≃ₗ[K] (integral X (n+1) →ₗ[ℤ] K) := by
  haveI := singular_projective X (n-1)
  haveI := singular_projective X (n+1-1)
  exact LinearEquiv.ofBijective (universal _ _ _) ⟨universal_injective,universal_surjective⟩

theorem singular_one (X : TopCat.{0}) (K : Type) [CommRing K]
    [Subsingleton (integral X 1)] : Subsingleton (Singular X K 1) := by
  haveI := projective_zero X
  refine ⟨fun x y => (singularUniversal X K 0).injective ?_⟩
  apply LinearMap.ext
  intro z
  rw [Subsingleton.elim z 0,map_zero,map_zero]

theorem singular_two_free (i : Y ⟶ X) [Subsingleton (integral Y 1)]
    [Module.Finite ℤ (integral Y 2)] (hi : Function.Surjective (onHomology i 2)) :
    Module.Finite ℤ (Singular Y ℤ 2 ⧸ LinearMap.range (restrict i ℤ 2)) ∧
    Module.Free ℤ (Singular Y ℤ 2 ⧸ LinearMap.range (restrict i ℤ 2)) := by
  haveI := Module.Free.of_subsingleton ℤ (integral Y 1)
  haveI := singular_projective Y (1-1)
  haveI := singular_projective X 1
  exact restrictionCoker_free (n := 1) (Node.Cohomology.push i) hi

end
end ConjectureE.GeometricCohomology.Lefschetz
