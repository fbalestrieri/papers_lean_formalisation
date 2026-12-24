import Transfer.WeilBaseEmbeddings
import Transfer.WeilBaseProduct
import Transfer.ExteriorRational

/-!
# Scalar extension of the Weil transfer on cycles

Compare the geometric tuple at a projected point with the original tuple
at the corresponding embedding of K. Multiplication and the disjoint
union of embeddings then give an equality of signed cycles on the product.
-/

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

open ConjectureE.Weil (fieldMap fieldMap_over)
variable {Ω : Type} [Field Ω] [Algebra L Ω]

def test (i : I) (a : F i →ₐ[L] Ω) :
    Spec (.of Ω) ⟶ scalarExtension (F i) (scalarMap (k := L) Ω) :=
  pullback.lift (𝟙 _) (fieldMap a) (by rw [Category.id_comp]; exact (fieldMap_over a).symm)

@[reassoc]
theorem test_fst (i : I) (a : F i →ₐ[L] Ω) :
    test i a ≫ extensionProjection (F i) _ = 𝟙 _ := pullback.lift_fst ..

@[reassoc]
theorem test_snd (i : I) (a : F i →ₐ[L] Ω) :
    test i a ≫ extensionStructure (F i) _ = fieldMap a := pullback.lift_snd ..

variable [Fintype I] [Algebra k Ω] [IsScalarTower k L Ω] [IsAlgClosed Ω]

variable [CharZero K] [∀ i, CharZero (F i)]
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

local notation "V" => factorMap p c u
local notation "t₀" => scalarMap (k := L) Ω

section
variable (i : I) (a : F i →ₐ[L] Ω)

omit [Fintype I] [Algebra k Ω] [IsScalarTower k L Ω] [IsAlgClosed Ω] [CharZero K] [∀ i, CharZero (F i)] in
theorem test_factor (y : Points (V i) Ω) :
    test i a ≫ (extendOverHom (F i) y).val = insert (c i) ((P) i) (u i) y a := by
  apply pullback.hom_ext
  · change (_ ≫ relativeMap (F i) _ _ _) ≫ extensionProjection (F i) _ = _
    rw [Category.assoc,relativeMap_projection,test_fst_assoc]
    exact (pullback.lift_fst ..).symm
  · change (_ ≫ relativeMap (F i) _ _ _) ≫ extensionStructure (F i) _ = _
    rw [Category.assoc,relativeMap_structure,test_snd]
    exact (pullback.lift_snd ..).symm

omit [Fintype I] [IsAlgClosed Ω] [CharZero K] [∀ i, CharZero (F i)] in
theorem test_original (x : Points (K := L) W' Ω) :
    test i a ≫ A.part t₀ i ≫
      (extendOverHom K (basePoints W (scalarMap (k := k) L) t₀ x)).val =
        insert b p j (forgetBase b p j x) (A.restrictEmbedding ⟨i,a⟩) := by
  apply pullback.hom_ext
  · change (_ ≫ _ ≫ relativeMap K _ _ _) ≫ extensionProjection K _ = _
    rw [Category.assoc,Category.assoc,relativeMap_projection,part_fst_assoc,
      test_fst_assoc]
    exact (pullback.lift_fst ..).symm
  · change (_ ≫ _ ≫ relativeMap K _ _ _) ≫ extensionStructure K _ = _
    rw [Category.assoc,Category.assoc,relativeMap_structure,part_snd,test_snd_assoc,
      A.restrictEmbedding_triangle i a]
    exact (pullback.lift_snd ..).symm

variable [CharZero k] [CharZero L] [Module.Finite k K] [∀ i, Module.Finite L (F i)]
/-- Under the actual product projection, each geometric coordinate lands
at the original point for the restricted embedding. -/
theorem tuple_factor (x : Points (K := L) W' Ω) :
    (tuple (c i) ((P) i) (u i) (overComp x (A.factorProjection b p j c u i)) a).val ≫
      ZeroCycle.projection (F i) p =
      (tuple b p j (forgetBase b p j x) (A.restrictEmbedding ⟨i,a⟩)).val := by
  let y := overComp x (A.factorProjection b p j c u i)
  have he := A.productEquiv_eval t₀ b p j c u x i
  rw [A.productEquiv_proj] at he
  change ((extendOverHom (F i) y).val ≫ evaluation (c i) ((P) i) (i := u i)) ≫
      ZeroCycle.projection (F i) p =
    A.part t₀ i ≫ (extendOverHom K (basePoints W (scalarMap (k := k) L) t₀ x)).val ≫
      evaluation b p (i := j) at he
  rw [tuple_apply,tuple_apply,← test_factor p c u i a y,← A.test_original b p j i a x]
  simpa only [Category.assoc] using congrArg (test i a ≫ ·) he
end

variable [CharZero k] [CharZero L] [Module.Finite k K] [∀ i, Module.Finite L (F i)]
  [IsProper p] [IsAlgClosure L Ω]

/-- Geometric weight of the projected norm. -/
theorem value_factor (z : ZeroCycle X) (x : Points W' Ω) (i : I) :
    value (transfer (c i) ((P) i) (u i) (ZeroCycle.baseChange (F i) p z))
      (x.val ≫ (A.factorProjection b p j c u i).val) =
        ∏ a : F i →ₐ[L] Ω, value z
          (tuple b p j (forgetBase b p j x) (A.restrictEmbedding ⟨i,a⟩)).val := by
  let y := overComp x (A.factorProjection b p j c u i)
  have H := component_value p (c i) (u i) z (tuple (c i) ((P) i) (u i) y)
  rw [Equiv.symm_apply_apply] at H
  exact H.trans (Finset.prod_congr rfl fun a _ => congrArg (value z)
    (A.tuple_factor b p j c u i a x))

/-- Lemma 4.1(iv) on signed cycles, with actual product projections. -/
theorem transfer_baseChange (z : ZeroCycle X) :
    ZeroCycle.baseChange L W (transfer b p j z) =
      (A.schemeProduct b p j c u).exterior
        (fun i => transfer (c i) ((P) i) (u i) (ZeroCycle.baseChange (F i) p z)) := by
  let Ω' := AlgebraicClosure L
  apply ext_value W' Ω'
  intro x
  rw [SchemeProduct.value_exterior,value_baseChange W _ x]
  change value (transfer b p j z) (forgetBase b p j x).val = _
  rw [value_transfer,← Equiv.prod_comp (A.embeddings (Ω := Ω')),Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => (A.value_factor b p j c u z x i).symm

end ConjectureE.Transfer.Weil.TensorFactors
