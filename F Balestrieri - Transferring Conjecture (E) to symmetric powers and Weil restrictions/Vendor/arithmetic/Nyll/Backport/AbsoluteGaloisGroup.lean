/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2023 María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández
-/

module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
@[expose] public noncomputable section

namespace Field

variable (K L : Type*) [Field K] [Field L]
local notation "G_K" => absoluteGaloisGroup

section

variable [Algebra K L] [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

open IntermediateField in
/-- A commuting square of two fields and their algebraic closures induces a continuous homomorphism
of their absolute Galois groups. -/
@[simps!]
noncomputable def absoluteGaloisGroup.mapOfAlgebra : G_K L →ₜ* G_K K :=
  letI F : G_K L →* G_K K := (AlgEquiv.restrictNormalHom _).comp
    (show Gal(AlgebraicClosure L/L) →* Gal(AlgebraicClosure L/K) from
      ⟨⟨fun σ => σ.restrictScalars K, rfl⟩, fun _ _ => rfl⟩)
  { __ := F
    continuous_toFun := by
      classical
      let f := IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L)
      apply continuous_of_continuousAt_one F
      rw [ContinuousAt, map_one]
      refine ((galGroupBasis L (AlgebraicClosure L)).nhds_one_hasBasis.tendsto_iff
        (galGroupBasis K (AlgebraicClosure K)).nhds_one_hasBasis).mpr ?_
      rintro _ ⟨_, ⟨F, hF : FiniteDimensional _ _, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨adjoin L (F.map f), ?_, rfl⟩, rfl⟩, fun σ hσ x ↦ ?_⟩
      · suffices Algebra.EssFiniteType L (adjoin L (F.map f : Set (AlgebraicClosure L))) by
          apply Algebra.finite_of_essFiniteType_of_isAlgebraic
        replace hF : Algebra.EssFiniteType K F := inferInstance
        rw [essFiniteType_iff] at hF ⊢
        obtain ⟨s, rfl⟩ := hF
        use s.image f
        rw [adjoin_map, Finset.coe_image]
        have hsubset : (adjoin K (f '' (s : Set _))) ≤
            (adjoin L (f '' (s : Set _))).restrictScalars K :=
          adjoin_le_iff.mpr (subset_adjoin L _)
        apply le_antisymm
        · exact adjoin_le_iff.mpr fun x hx => subset_adjoin L _ (subset_adjoin K _ hx)
        · exact adjoin_le_iff.mpr fun x hx => hsubset hx
      · exact f.injective <| ((σ.restrictScalars K).restrictNormal_commutes
          (AlgebraicClosure K) x).trans <| hσ ⟨f x, subset_adjoin _ _ ⟨_, x.2, rfl⟩⟩ }

end

variable {K L} in
/-- An embedding of fields induces a continuous homomorphism of absolute Galois groups.
Note that this depends on an arbitrary choice of embedding of the algebraic closures. -/
@[simps!]
noncomputable def absoluteGaloisGroup.map (f : K →+* L) : G_K L →ₜ* G_K K :=
  letI : Algebra K L := f.toAlgebra
  letI g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  absoluteGaloisGroup.mapOfAlgebra K L

end Field
