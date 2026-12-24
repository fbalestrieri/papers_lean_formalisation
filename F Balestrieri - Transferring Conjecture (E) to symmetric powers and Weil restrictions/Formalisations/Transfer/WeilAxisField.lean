import Transfer.PicardSplit
import Mathlib.Algebra.Module.StablyFree.Basic

/-! # A finite splitting field with a prescribed point

A finite Galois extension can simultaneously split K over k and contain
the residue field of a closed point. Over this field all embeddings of K
give explicit components of the finite étale algebra.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Weil.Kummer
open SheafLift SheafLift.RootTrace Infinitesimal Brauer
open ConjectureE.Weil ProjectiveWeil WeilEvaluation
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Axis

variable {k K E Ω : Type} [Field k] [CharZero k] [Field K] [Field E] [Field Ω]
    [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    [Module.Finite k K] [Normal k E]

omit [Module.Finite k K] [CharZero k] in
theorem splits (x : K) :
    (Polynomial.map (algebraMap k E) (minpoly k x)).Splits := by
  rw [← minpoly.algebraMap_eq (algebraMap K E).injective]
  exact Normal.splits (inferInstance : Normal k E) _

omit [CharZero k] in
/-- All embeddings of K in an algebraic closure factor through any
fixed embedding of the splitting field. -/
theorem through [Algebra k Ω] (a : E →ₐ[k] Ω) (b : K →ₐ[k] Ω) :
    ∃ d : K →ₐ[k] E, a.comp d = b := by
  letI : Algebra E Ω := a.toRingHom.toAlgebra
  haveI : IsScalarTower k E Ω := IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  let e : (K →ₐ[k] E) ≃ (K →ₐ[k] Ω) :=
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits Ω E splits
  obtain ⟨d,hd⟩ := e.surjective b
  exact ⟨d,hd⟩

theorem bijective :
    Function.Bijective (CyclicDetection.splitMap (k := k) (E := K) (F := E)) := by
  have h : Module.finrank E (E ⊗[k] K) = Module.finrank E ((K →ₐ[k] E) → E) := by
    rw [Module.finrank_baseChange,Module.finrank_pi,AlgHom.card_of_splits k K E splits]
  have s := CyclicDetection.pi_surjective _ (AlgHom.liftEquiv k E K E).injective
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
    (f := CyclicDetection.splitMap.toLinearMap)).mpr s,s⟩

def split : E ⊗[k] K ≃ₐ[E] ((K →ₐ[k] E) → E) :=
  AlgEquiv.ofBijective CyclicDetection.splitMap bijective

theorem rho_eq (d : K →ₐ[k] E) : rho split d = fieldMap d := by
  unfold rho summand splitStructure extensionStructure fieldMap
  erw [Category.assoc,pullbackSpecIso_inv_snd,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change ((AlgHom.liftEquiv k E K E) d) (1 ⊗ₜ[k] x) = d x
  rw [AlgHom.liftEquiv_tmul,one_smul]

variable (K) in
theorem common_field {R : Scheme.{0}} (q : R ⟶ space k) (hq : Variety q) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Algebra K E)
      (_ : IsScalarTower k K E) (_ : Module.Finite K E) (_ : Normal k E)
      (x : space E ⟶ R), x ≫ q = fieldExtensionMap E := by
  haveI := hq.nonempty q
  haveI := hq.proper q
  obtain ⟨y⟩ := ZeroCycle.closed_exists q
  let B : Type := R.residueField y.val
  letI : Algebra k B := (residueMap q y.val).toAlgebra
  haveI : Module.Finite k B := residueMap_finite q y
  let f : K →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let g : B →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  obtain ⟨s,hs,h⟩ := NormalOpen.subalgebra_generators f
  obtain ⟨t,ht,u⟩ := NormalOpen.subalgebra_generators g
  haveI := (hs.union ht).to_subtype
  let E := FiniteGaloisIntermediateField.adjoin k (s ∪ t)
  have he := FiniteGaloisIntermediateField.subset_adjoin k (s ∪ t)
  let i : K →ₐ[k] E := f.codRestrict E.toIntermediateField.toSubalgebra
    (h _ (Set.Subset.trans Set.subset_union_left he))
  let j : B →ₐ[k] E := g.codRestrict E.toIntermediateField.toSubalgebra
    (u _ (Set.Subset.trans Set.subset_union_right he))
  letI : Algebra K E := i.toRingHom.toAlgebra
  haveI : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  haveI := Module.Finite.of_restrictScalars_finite k K E
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,spec j.toRingHom ≫ R.fromSpecResidueField y.val,?_⟩
  have hq' : R.fromSpecResidueField y.val ≫ q = fieldExtensionMap B :=
    ZeroCycle.residue_over_base q y
  rw [Category.assoc,hq',spec_over]

end Axis
end
end ConjectureE.Transfer.Weil.Kummer
