import ConjectureEGeometry.BrauerSheafNorm

/-! # Restricting a transfer to a component

For a map `j : Z ⟶ X` over the base via `f : X ⟶ Y`, restriction to `Z`
and transfer along `j ≫ f` can be computed using `f` alone by restricting
the coefficient sheaf before applying the norm. This identifies the
cohomological contribution of a single summand of a discrete fibre.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 3500
variable {X Y Z : Scheme.{u}} (j : Z ⟶ X) (f : X ⟶ Y)

private abbrev integers := AddCommGrpCat.of (ULift.{u} ℤ)
private abbrev diagonal {S T : Scheme.{u}} (g : S ⟶ T) :=
  (etaleAdj g).homEquiv _ _ ((inverseImageConstant g).hom.app integers)

private theorem component_diagonal : diagonal (j ≫ f) = diagonal f ≫
    (etaleDirectImage f).map (diagonal j) ≫ (directImageComp j f).hom.app _ := by
  simp only [diagonal, transpose_inverseImageConstant]
  apply coefficientToDirect_comp
  intro U
  change 𝟙 integers = 𝟙 integers ≫ 𝟙 integers ≫ 𝟙 integers
  simp

private def componentFunctorMap :
    etaleDirectImage f ⟶ etaleInverseImage j ⋙ etaleDirectImage (j ≫ f) where
  app P := (etaleDirectImage f).map ((etaleAdj j).unit.app P) ≫
    (directImageComp j f).hom.app ((etaleInverseImage j).obj P)
  naturality {P Q} g := by
    have h : g ≫ (etaleAdj j).unit.app Q = (etaleAdj j).unit.app P ≫
        (etaleDirectImage j).map ((etaleInverseImage j).map g) := (etaleAdj j).unit.naturality g
    rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc, Category.assoc]
    apply congrArg ((etaleDirectImage f).map ((etaleAdj j).unit.app P) ≫ ·)
    exact (directImageComp j f).hom.naturality ((etaleInverseImage j).map g)

/-- Restriction of units to a component, viewed over the common base. -/
def componentUnits : (etaleDirectImage f).obj (multiplicativeGroup X) ⟶
    (etaleDirectImage (j ≫ f)).obj (multiplicativeGroup Z) :=
  (etaleDirectImage f).map (unitsToDirectImage j) ≫ (directImageComp j f).hom.app _

private theorem componentFunctorMap_app {P : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {Q : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}} (g : (etaleInverseImage j).obj P ⟶ Q) :
    (componentFunctorMap j f).app P ≫ (etaleDirectImage (j ≫ f)).map g =
      (etaleDirectImage f).map ((etaleAdj j).homEquiv _ _ g) ≫ (directImageComp j f).hom.app Q := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  change (_ ≫ _) ≫ _ = _
  rw [Category.assoc, ← (directImageComp j f).hom.naturality g]
  rfl

private theorem component_source :
    diagonal f ≫ (componentFunctorMap j f).app _ =
      diagonal (j ≫ f) ≫ (etaleDirectImage (j ≫ f)).map ((inverseImageConstant j).inv.app integers) := by
  apply (cancel_mono ((etaleDirectImage (j ≫ f)).map ((inverseImageConstant j).hom.app integers))).mp
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id,
    componentFunctorMap_app, component_diagonal]

private theorem component_target :
    (componentFunctorMap j f).app (multiplicativeGroup X) ≫
      (etaleDirectImage (j ≫ f)).map (inverseImageUnits j) = componentUnits j f := by
  rw [componentFunctorMap_app, componentUnits]
  exact congrArg (fun h => (etaleDirectImage f).map h ≫ _) (Equiv.apply_symm_apply _ _)

local instance {S T : Scheme.{u}} (g : S ⟶ T) : (etaleDirectImage g).IsRightAdjoint := (etaleAdj g).isRightAdjoint
local instance {S T : Scheme.{u}} (g : S ⟶ T) : (etaleInverseImage g).IsLeftAdjoint := (etaleAdj g).isLeftAdjoint
local instance {S T : Scheme.{u}} (g : S ⟶ T) : (etaleDirectImage g).Additive := Functor.additive_of_preserves_binary_products _
local instance {S T : Scheme.{u}} (g : S ⟶ T) : (etaleInverseImage g).Additive := Functor.additive_of_preserves_binary_products _

/-- In every degree, transfer after restriction along a component is computed
by restricting the coefficient norm. No geometric splitting assumption is needed. -/
theorem cohomologicalTransfer_component [PreservesFiniteColimits (etaleDirectImage f)]
    [PreservesFiniteColimits (etaleDirectImage (j ≫ f))]
    (N : (etaleDirectImage (j ≫ f)).obj (multiplicativeGroup Z) ⟶ multiplicativeGroup Y)
    (n : ℕ) (b : Sheaf.H.{u} (multiplicativeGroup X) n) :
    cohomologicalTransfer f (componentUnits j f ≫ N) n b =
      cohomologicalTransfer (j ≫ f) N n (cohomologicalPullback j n b) := by
  apply transport_ext_comp (etaleInverseImage j) (etaleDirectImage (j ≫ f)) (etaleDirectImage f)
    (componentFunctorMap j f) b ((inverseImageConstant j).inv.app integers) (inverseImageUnits j)
    (diagonal _) N (diagonal _) _ (component_source j f)
  rw [← component_target j f, Category.assoc]

private theorem extPost_sum {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {A B D : C} {n : ℕ} (e : Ext.{u} A B n) {ι : Type v}
    (s : Finset ι) (m : ι → (B ⟶ D)) :
    extPost e (∑ i ∈ s, m i) = ∑ i ∈ s, extPost e (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extPost]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi,
      extPost, Ext.mk₀_add, Ext.comp_add]; exact congrArg (_ + ·) ih

/-- In every cohomological degree the transfer defined by the sum of the
component norms is the sum of the corresponding transfers of the restrictions. -/
theorem cohomologicalTransfer_componentSum {ι : Type v} [Fintype ι]
    {Z : ι → Scheme.{u}} (j : ∀ i, Z i ⟶ X)
    [PreservesFiniteColimits (etaleDirectImage f)]
    [∀ i, PreservesFiniteColimits (etaleDirectImage (j i ≫ f))]
    (N : ∀ i, (etaleDirectImage (j i ≫ f)).obj (multiplicativeGroup (Z i)) ⟶ multiplicativeGroup Y)
    (n : ℕ) (b : Sheaf.H.{u} (multiplicativeGroup X) n) :
    cohomologicalTransfer f (∑ i, componentUnits (j i) f ≫ N i) n b =
      ∑ i, cohomologicalTransfer (j i ≫ f) (N i) n (cohomologicalPullback (j i) n b) := by
  change extPost (extPre (diagonal f) (b.mapExactFunctor (etaleDirectImage f))) _ = _
  rw [extPost_sum]
  exact Finset.sum_congr rfl fun i _ => cohomologicalTransfer_component (j i) f (N i) n b

end
end ConjectureEGeometry.EtaleBrauer
