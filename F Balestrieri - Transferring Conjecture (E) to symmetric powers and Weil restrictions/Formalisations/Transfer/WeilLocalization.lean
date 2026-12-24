import Transfer.WeilBasePoint

/-! # The norm congruence at the completions in Proposition 4.2 and §6 -/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.ProjectiveWeil ConjectureEGeometry.WeilAffine
open ConjectureEGeometry.AuxiliaryProduct (projGrading)
open ConjectureEGeometry.ZeroCycles.Localization (Factor FactorField)
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 3500
attribute [local instance] MvPolynomial.gradedAlgebra rightFactor factorCharZero

/-- Only the relative family construction is required over the factor
fields. Their projective embeddings are obtained by extending the original. -/
def FactorNorm {K : Type} [Field K] (L : Type) [Field L] [CharZero L]
    {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p] : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [Algebra K E] [Algebra L E] [Module.Finite L E]
    (d : ℕ) (u : ZeroCycle.extended E p ⟶ Proj (projGrading E d)) [IsClosedImmersion u],
    RelativeNorm (Module.finBasis L E) (ZeroCycle.structureMap E p) u

variable {k K L : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  [Module.Finite k K] [Field L] [CharZero L] [Algebra k L]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p]
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]
  (h : RelativeNorm b p j) (hp : ProjectiveOver p) (hF : FactorNorm L p)

local notation "W" => structureMap b p (i := j)
local notation "W'" => ZeroCycle.structureMap L W

include hp hF in
/-- The factor congruences yield a section satisfying both the desired
congruence and the evaluation equations under the projective counit. -/
theorem TensorFactors.exists_tuple {I : Type} [Fintype I] {F : I → Type}
    [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra L (F i)] [∀ i, Algebra K (F i)]
    [∀ i, Module.Finite L (F i)] (A : TensorFactors k K L F)
    (z : CH0 p) (x : ∀ i, RationalPoint (ZeroCycle.structureMap (F i) p)) (n : ℕ)
    (hx : ∀ i, ModN.mkQ n (CH0.scalarExtension (F i) p z) =
      ModN.mkQ n (RationalPoint.cls _ (x i))) :
    ∃ t : RationalPoint W',
      (∀ i, A.inclusion i ≫ tensorTest (K := K) (pointEquiv W L t) ≫ evaluation b p (i := j) =
        (x i).val ≫ ZeroCycle.projection (F i) p) ∧
      ModN.mkQ n (CH0.scalarExtension L W (chow b p j h z)) =
        ModN.mkQ n (RationalPoint.cls W' t) := by
  obtain ⟨d,v,hv,he⟩ := hp
  choose u hu using fun i => ProjectiveSpace.embedding_extension
    (ZeroCycle.toBase K (F i)) p v he
  letI : ∀ i, IsClosedImmersion (u i) := fun i => (hu i).1
  let c (i : I) := Module.finBasis L (F i)
  let t := A.tuplePoint (υ := fun i => Fin (Module.finrank L (F i))) (τ := fun _ => Fin (d+1))
    b p j c u x
  exact ⟨t,A.tuplePoint_eval (τ := fun _ => Fin (d+1)) b p j c u x,
    A.tuplePoint_congr (τ := fun _ => Fin (d+1)) b p j c u h
      (fun i => hF (F i) d (u i)) z x n hx⟩

local notation "J" => Factor k L K
local notation "B" => FactorField k L K

include hp hF in
/-- Local comparison on the original Weil restriction. The conclusion
uses the actual point corresponding to the local points x i on the tensor
factors. No congruence in a modified Chow group is needed. -/
theorem localPoint_congr (z : CH0 p)
    (x : ∀ i : J, RationalPoint (ZeroCycle.structureMap (B i) p)) (n : ℕ)
    (hx : ∀ i, ModN.mkQ n (CH0.scalarExtension (B i) p z) =
      ModN.mkQ n (RationalPoint.cls _ (x i))) :
    ModN.mkQ n (CH0.scalarExtension L W (chow b p j h z)) =
      ModN.mkQ n (RationalPoint.cls W' (localPoint b p j x)) := by
  obtain ⟨t,ht,he⟩ := TensorFactors.exists_tuple b p j h hp hF
    (TensorFactors.canonical k K L) z x n hx
  have H : t = localPoint b p j x := by
    apply (localEquiv b p j).injective
    rw [localPoint,Equiv.apply_symm_apply]
    funext i
    apply (pointEquiv p (B i)).injective
    exact Subtype.ext ((localEquiv_eval b p j t i).symm.trans (ht i))
  rwa [← H]

end ConjectureE.Transfer.Weil
