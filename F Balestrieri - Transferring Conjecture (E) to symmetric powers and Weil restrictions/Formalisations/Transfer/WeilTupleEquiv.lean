import Transfer.WeilNorm
import Transfer.PushdownPoints
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Local points and trace evaluation for any tensor decomposition

Work with a specified family of fields, so the results also apply
literally to the completions at the places above a given place.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ProjectiveWeil ConjectureEGeometry.WeilAffine
open ConjectureEGeometry.WeilEvaluation
open ConjectureEGeometry.ZeroCycles (extensionProjection extensionStructure)
namespace ConjectureE.Transfer.Weil
open Adelic Brauer Lifting Adelic.Arithmetic GeometricModels CompletionFactors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
  ConjectureE.Weil.projection_lfp ZeroCycle.finite_over_base flat_over_field

section
variable {k K L : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  [Module.Finite k K] [Field L] [CharZero L] [Algebra k L]

omit [CharZero k] [CharZero K] [CharZero L] [Module.Finite k K] in
theorem tensor_relative {Y : Scheme.{0}} {q : Y ⟶ Spec (.of k)} (t : Points q L) :
    (tensorSchemeIso (k := k) (K := K) L).hom ≫ relativeMap K q t.val t.property =
      tensorTest (K := K) t := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ extensionProjection K q = pullback.lift _ _ _ ≫ pullback.fst _ _
    rw [Category.assoc,relativeMap_projection,pullback.lift_fst]
    rfl
  · change (_ ≫ _) ≫ extensionStructure K q = _ ≫ pullback.snd _ _
    rw [Category.assoc,relativeMap_structure,tensorTest_snd]
    exact tensorSchemeIso_snd

end

namespace TensorFactors

variable {k K L : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  [Module.Finite k K] [Field L] [CharZero L] [Algebra k L]
  {I : Type} [Fintype I] {F : I → Type} [∀ i, Field (F i)]
  [∀ i, Algebra L (F i)] [∀ i, Algebra K (F i)] [∀ i, Module.Finite L (F i)]
  (A : TensorFactors k K L F)
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "W" => structureMap b p (i := j)
local notation "ε" => ProjectiveWeil.evaluation b p (i := j)
local notation "P" => fun i : I => ZeroCycle.structureMap (F i) p

/-- Points on the components of the finite algebra. -/
def componentEquiv :
    OverHom (extensionStructure K (scalarMap (k := k) L)) p ≃ ∀ i, Points p (F i) where
  toFun x i := ⟨A.summand i ≫ x.val,by rw [Category.assoc,x.property,A.summand_snd]; rfl⟩
  invFun x := ⟨Cofan.IsColimit.desc A.coefficientColimit (fun i => (x i).val),by
    apply Cofan.IsColimit.hom_ext A.coefficientColimit
    intro i
    rw [Cofan.IsColimit.fac_assoc,(x i).property]
    exact (A.summand_snd i).symm⟩
  left_inv x := Subtype.ext (Cofan.IsColimit.hom_ext A.coefficientColimit _ _ fun i =>
    Cofan.IsColimit.fac A.coefficientColimit _ i)
  right_inv x := funext fun i => Subtype.ext
    (Cofan.IsColimit.fac A.coefficientColimit (fun j => (x j).val) i)

/-- The tuple corresponding to an L-valued point under adjunction. -/
def tupleEquiv : RationalPoint (ZeroCycle.structureMap L W) ≃
    (∀ i, RationalPoint ((P) i)) :=
  (pointEquiv W L).trans <| (pointsEquiv b p (i := j) (scalarMap (k := k) L)).trans <|
    (A.componentEquiv p).trans <| Equiv.piCongrRight fun i => (pointEquiv p (F i)).symm

omit [CharZero k] [CharZero L] [Module.Finite k K] [∀ i, Module.Finite L (F i)] in
theorem tupleEquiv_eval (t : RationalPoint (ZeroCycle.structureMap L W)) (i : I) :
    A.summand i ≫ relativeMap K W (pointEquiv W L t).val (pointEquiv W L t).property ≫ ε =
      (A.tupleEquiv b p j t i).val ≫ ZeroCycle.projection (F i) p :=
  (pullback.lift_fst ..).symm

omit [CharZero k] [CharZero L] [Module.Finite k K] [∀ i, Module.Finite L (F i)] in
theorem tupleEquiv_tuplePoint [∀ i, CharZero (F i)]
    {υ τ : I → Type} [∀ i, Fintype (υ i)] [∀ i, DecidableEq (υ i)]
    (c : ∀ i, Module.Basis (υ i) L (F i))
    (u : ∀ i, ZeroCycle.extended (F i) p ⟶ Proj (MvPolynomial.homogeneousSubmodule (τ i) (F i)))
    [∀ i, IsClosedImmersion (u i)] (x : ∀ i, RationalPoint ((P) i)) :
    A.tupleEquiv b p j (A.tuplePoint b p j c u x) = x := by
  funext i
  apply (pointEquiv p (F i)).injective
  apply Subtype.ext
  change _ ≫ ZeroCycle.projection (F i) p = _ ≫ ZeroCycle.projection (F i) p
  rw [← A.tupleEquiv_eval b p j,TensorFactors.summand,Category.assoc,← Category.assoc _ _ ε,tensor_relative]
  exact A.tuplePoint_eval b p j c u x i

omit [CharZero k] in
theorem trace_tuple (t : RationalPoint (ZeroCycle.structureMap L W)) (a : Br X) :
    brauerPullback (t.val ≫ ZeroCycle.projection L W) (ConjectureE.Weil.trace W ε a) =
      ∑ i, corestrict (K := L) (brauerPullback
        ((A.tupleEquiv b p j t i).val ≫ ZeroCycle.projection (F i) p) a) := by
  let x := pointEquiv W L t
  let v := extensionProjection K (WeilAffine.scalarMap (k := k) L)
  have he (i : I) : A.summand i ≫ v = ZeroCycle.toBase L (F i) := A.summand_fst i
  haveI (i : I) : IsFinite (A.summand i ≫ v) := by rw [he]; infer_instance
  haveI (i : I) : Flat (A.summand i ≫ v) := by rw [he]; infer_instance
  haveI (i : I) : LocallyOfFinitePresentation (A.summand i ≫ v) := by rw [he]; infer_instance
  have sq := ConjectureE.Weil.relative_square (K := K) W
    (WeilAffine.scalarMap (k := k) L) x.val x.property
  change brauerPullback x.val (finiteFlatBrauerTrace (extensionProjection K W)
    (brauerPullback ε a)) = _
  rw [finiteFlatBrauerTrace_baseChange _ sq,trace_coproduct v A.summand A.coefficientColimit]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_congr _ _ (he i),← AddMonoidHom.comp_apply (brauerPullback (relativeMap _ _ _ _)),
    ← brauerPullback_comp,← AddMonoidHom.comp_apply (brauerPullback (A.summand i)),
    ← brauerPullback_comp,A.tupleEquiv_eval]
  rfl

end TensorFactors
end
end ConjectureE.Transfer.Weil
