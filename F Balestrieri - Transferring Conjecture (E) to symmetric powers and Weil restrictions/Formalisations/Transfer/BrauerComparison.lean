import Transfer.BrauerStability
import Transfer.BrauerInjectivity

/-! # Lemma 2.4 over the original number field -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer
open SheafLift
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {k L : Type} [Field k] [Field L] [Algebra k L] {X : Scheme.{0}} (p : X ⟶ space k) {n : ℕ}

/-- Disjointness persists on passing to a subextension. -/
theorem tensor_isField_of_le [Module.Finite k L] {D M : Level k}
    (h : D ≤ M) (disj : IsField (M ⊗[k] L)) : IsField (D ⊗[k] L) := by
  let b : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  letI : Algebra L (AlgebraicClosure k) := b.toRingHom.toAlgebra
  haveI : IsScalarTower k L (AlgebraicClosure k) := IsScalarTower.of_algebraMap_eq' b.comp_algebraMap.symm
  have hd : M.toIntermediateField.LinearDisjoint L :=
    IntermediateField.LinearDisjoint.of_isField disj
  have he : D.toIntermediateField.LinearDisjoint L := hd.of_le_left h
  exact he.isField_of_isAlgebraic (Or.inr inferInstance)

/-- Lemma 2.4. Restriction, an additive homomorphism
on the Brauer quotients, is bijective on their P-primary parts. -/
theorem lemma_2_4 [NumberField k] [Finite (ModuloConstants p)] (hp : Variety p)
    (P : Finset ℕ) (hP : ∀ ℓ ∈ P, Nat.Prime ℓ) :
    ∃ M : Level k, ∀ (L : Type) [Field L] [Algebra k L] [Module.Finite k L],
      IsField (M ⊗[k] L) →
      Set.BijOn (restrictModulo p L) {x | Primary P x} {y | Primary P y} := by
  obtain ⟨D,hD⟩ := lemma_2_4_surjective_of_finite p hp P hP
  obtain ⟨M,hle,hM⟩ := picard_stage_of_finite p hp D
  refine ⟨M,?_⟩
  intro L _ _ _ hd
  refine ⟨?_,(restrictModulo_injective_of_finite p hp hM hd).injOn,?_⟩
  · rintro a ⟨r,hr⟩
    exact ⟨r,by rw [← map_nsmul,hr,map_zero]⟩
  · intro y hy
    exact hD L (tensor_isField_of_le hle hd) y hy

end
end ConjectureE.Transfer
