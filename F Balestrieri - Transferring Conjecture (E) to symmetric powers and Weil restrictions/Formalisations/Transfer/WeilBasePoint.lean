import Transfer.WeilBaseChow

/-! # The tuple point and the original counit of the Weil restriction -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil ConjectureEGeometry.WeilAffine
open ConjectureEGeometry.WeilEvaluation ConjectureEGeometry.ZeroCycles
noncomputable section

namespace ConjectureE.Transfer.Weil.TensorFactors

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 3500
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {I : Type} {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra L (F i)] [∀ i, Algebra K (F i)]
  (A : TensorFactors k K L F)

/-- Over the identity parameter the i-th component is Spec (F i). -/
def componentTest (i : I) : Spec (.of (F i)) ⟶
    scalarExtension (F i) (𝟙 (Spec (.of L))) :=
  pullback.lift (scalarMap (k := L) (F i)) (𝟙 _) (by rw [Category.id_comp,Category.comp_id]; rfl)

@[reassoc] theorem componentTest_fst (i : I) :
    componentTest (L := L) i ≫ extensionProjection (F i) _ = scalarMap (k := L) (F i) :=
  pullback.lift_fst ..

@[reassoc] theorem componentTest_snd (i : I) :
    componentTest (L := L) i ≫ extensionStructure (F i) _ = 𝟙 _ :=
  pullback.lift_snd ..

variable [Fintype I] [CharZero K] [∀ i, CharZero (F i)]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]
  {υ τ : I → Type} [∀ i, Fintype (υ i)] [∀ i, DecidableEq (υ i)]
  (c : ∀ i, Module.Basis (υ i) L (F i))
  (u : ∀ i, ZeroCycle.extended (F i) p ⟶ Proj (MvPolynomial.homogeneousSubmodule (τ i) (F i)))
  [∀ i, IsClosedImmersion (u i)]

local notation "W" => structureMap b p (i := j)
local notation "W'" => ZeroCycle.structureMap L W
local notation "P" => fun i : I => ZeroCycle.structureMap (F i) p

local notation "idL" => (𝟙 (Spec (CommRingCat.of L)))
local notation "ε" => evaluation b p (i := j)

omit [Fintype I] [CharZero K] [∀ i, CharZero (F i)] in
theorem component_tensor (y : RationalPoint W') (i : I) :
    componentTest (L := L) i ≫ A.part idL i ≫
      (extendOverHom K (basePoints W (scalarMap (k := k) L) idL y)).val =
        A.inclusion i ≫ tensorTest (K := K) (pointEquiv W L y) := by
  apply pullback.hom_ext
  · change (_ ≫ _ ≫ relativeMap K _ _ _) ≫ extensionProjection K _ =
      (_ ≫ _) ≫ extensionProjection K _
    rw [Category.assoc,Category.assoc,relativeMap_projection,part_fst_assoc,
      componentTest_fst_assoc,Category.assoc]
    change _ = A.inclusion i ≫ pullback.lift _ _ _ ≫ pullback.fst _ _
    rw [pullback.lift_fst]
    exact (A.summand_fst_assoc i (pointEquiv W L y).val).symm.trans (by
      unfold summand
      rw [Category.assoc]; rfl)
  · change (_ ≫ _ ≫ relativeMap K _ _ _) ≫ extensionStructure K _ =
      (_ ≫ _) ≫ pullback.snd _ _
    rw [Category.assoc,Category.assoc,relativeMap_structure,part_snd,componentTest_snd_assoc,
      Category.assoc,tensorTest_snd]
    exact (A.summand_snd i).symm.trans (by
      unfold summand
      rw [Category.assoc]
      exact congrArg (A.inclusion i ≫ ·) tensorSchemeIso_snd)

/-- The tuple defined through the scheme product has the required
componentwise equations under the actual universal evaluation. -/
theorem tuplePoint_eval (x : ∀ i, RationalPoint ((P) i)) (i : I) :
    A.inclusion i ≫ tensorTest (K := K) (pointEquiv W L (A.tuplePoint b p j c u x)) ≫ ε =
      (x i).val ≫ ZeroCycle.projection (F i) p := by
  let y := A.tuplePoint b p j c u x
  have he := A.productEquiv_eval idL b p j c u y i
  have hx : A.productEquiv idL b p j c u y i = rational (c i) ((P) i) (u i) (x i) := by
    rw [A.productEquiv_proj]
    exact Subtype.ext (A.projection_tuple b p j c u x i)
  rw [hx] at he
  change (relativeMap (F i) _ _ _ ≫ evaluation (c i) ((P) i) (i := u i)) ≫
      ZeroCycle.projection (F i) p =
    A.part idL i ≫ (extendOverHom K (basePoints W (scalarMap (k := k) L) idL y)).val ≫ ε at he
  rw [rational_eval] at he
  rw [← Category.assoc,← A.component_tensor b p j y i]
  simpa only [Category.assoc,componentTest_snd_assoc] using
    congrArg (componentTest (L := L) i ≫ ·) he.symm

end ConjectureE.Transfer.Weil.TensorFactors
