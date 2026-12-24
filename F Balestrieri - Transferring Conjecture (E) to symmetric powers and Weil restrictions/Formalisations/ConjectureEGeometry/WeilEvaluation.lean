import ConjectureEGeometry.WeilIteratedBaseChange

/-! # Scalar extension of the Weil evaluation morphism

To evaluate over a common extension of two fields, identify the two iterated
scalar extensions using their cartesian squares. The resulting morphism
respects the structure map to the common field.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.WeilEvaluation
open ZeroCycles ZeroCycles.Localization
noncomputable section
universe u

section Relative
variable {k : Type u} [Field k] (F : Type u) [Field F] [Algebra k F]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (.of k)} (q : Y ⟶ Spec (.of k)) (e : X ⟶ Y)
    (he : e ≫ q = p)

def relativeMap : scalarExtension F p ⟶ scalarExtension F q := he ▸ LocalBaseChange.map F e q

@[reassoc] theorem relativeMap_projection : relativeMap F q e he ≫ extensionProjection F q =
    extensionProjection F p ≫ e := by subst p; exact LocalBaseChange.map_projection F e q

@[reassoc] theorem relativeMap_structure : relativeMap F q e he ≫ extensionStructure F q =
    extensionStructure F p := by subst p; exact LocalBaseChange.map_structure F e q

end Relative

section Evaluation
variable {k : Type u} [Field k] [CharZero k] (K : Type u) [Field K] [Algebra k K]
  {R V : Scheme.{u}} (p : R ⟶ Spec (.of k)) [LocallyOfFiniteType p]
  (q : V ⟶ Spec (.of K)) [LocallyOfFiniteType q]
  (e : scalarExtension K p ⟶ V) [IsProper e] (he : e ≫ q = extensionStructure K p)

variable (F E : Type u) [Field F] [Field E] [CharZero F] [CharZero K]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [Algebra K E] [IsScalarTower k K E]

/-- At w|v, compare the two inclusions k ⊂ k_v ⊂ K_w and k ⊂ K ⊂ K_w
before applying the scalar extension of evaluation. -/
def localEvaluationMap : scalarExtension E (extensionStructure F p) ⟶ scalarExtension E q :=
  (iteratedExtensionIso F E p).hom ≫ (iteratedExtensionIso K E p).inv ≫ relativeMap E q e he

omit [CharZero k] [LocallyOfFiniteType p] [LocallyOfFiniteType q] [IsProper e] [CharZero F] [CharZero K] in
@[reassoc] theorem localEvaluationMap_over :
    localEvaluationMap K p q e he F E ≫ extensionStructure E q = extensionStructure E (extensionStructure F p) := by
  rw [localEvaluationMap, Category.assoc, Category.assoc, relativeMap_structure,
    ← iteratedExtensionIso_structure K E p, Iso.inv_hom_id_assoc, iteratedExtensionIso_structure]

end Evaluation

end
end ConjectureEGeometry.WeilEvaluation
