import ConjectureE.FinitePlaces.FullDecomposition
import ConjectureE.SheafLift.AdicRestriction
import ConjectureE.SheafLift.BrauerNorm

/-! # Vanishing at the fixed finite places -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option synthInstance.maxHeartbeats 35000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance high] FinitePlaces.nontriviallyNormed
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

open NumberField IsDedekindDomain ClassFieldTheory FieldCohomology
open FinitePlaces renaming Completion → CompAt

open FinitePlaces

variable {k : Type} [Field k] [CharZero k] [Algebra k K] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] [FiniteDimensional k E] [Fintype Gal(E/K)]
attribute [local instance] separable_etale

theorem fixed_finite [IsGalois K E] (w : FinitePlace E)
    (fixed : ∀ g : Gal(E/K), FinitePlaces.shift g w = w)
    {d : Classes k E} (hd : orbitSum (act k (K := K)) (two (gm k)) d = 0) :
    brauerPullback (spec (algebraMap E (CompAt w))) (br k E d) = 0 := by
  let v := below K w
  have h : Over w v := below_over w
  letI := overAlgebra h
  letI := completionScalars h
  letI := overContinuous h
  letI := local_finite w v h
  obtain ⟨hg,e,he⟩ := full_decomposition w v h fixed
  have hc : Continuous (algebraMap (CompAt v) (CompAt w)) := continuous_algebraMap _ _
  obtain ⟨b,hb⟩ := adic_surj v w hc
    (brauerPullback (spec (algebraMap E (CompAt w))) (br k E d))
  have ha : Above ((algebraMap K (CompAt v)).comp (algebraMap k K))
      (algebraMap E (CompAt w)) := by
    intro x
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply K (CompAt v) (CompAt w),
      IsScalarTower.algebraMap_apply K E (CompAt w),← IsScalarTower.algebraMap_apply k K E]
  rw [← hb]
  exact adic_kill v w hc b (norm_local ha e (fun g x => (he g x).symm) hd b hb)

end
end ConjectureE.SheafLift.Third
