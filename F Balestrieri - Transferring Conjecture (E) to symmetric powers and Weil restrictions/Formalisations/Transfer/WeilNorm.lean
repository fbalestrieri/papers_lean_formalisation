import Transfer.RelativeEquality
import Transfer.WeilLocalization

/-! # Lemma 4.1. Weil transfer on zero-dimensional Chow groups

The norm is a map of sets. Its construction here only requires properness
and a projective embedding, so it applies in particular to the smooth
projective geometrically integral varieties in the paper. -/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.ProjectiveWeil ConjectureEGeometry.WeilAffine
open ConjectureEGeometry.ZeroCycles.Localization (Factor FactorField)
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K L : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  [Module.Finite k K] [Field L] [CharZero L] [Algebra k L]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p]
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "W" => structureMap b p (i := j)

open Relative in
/-- The relative finite free family required to descend transfer to rational equivalence. -/
theorem relativeNorm : RelativeNorm b p j := by
  intro A _ _ _ _ _ g hg c hc
  obtain ⟨B, hB⟩ := Moving.pad (p := p) c hc (Moving.ofAlgebra g hg)
  letI : IsAffine B.obj := isAffine_of_isAffineHom B.f
  let R := model (Family.lineBase k) (Moving.parameterOver k B) b
  obtain ⟨C, _, _, _, _, u, hu, hC⟩ := (Moving.imageFamily b j B R).toAlgebra
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, u, hu, fun t => ?_⟩
  rw [← hC, Moving.out_image, hB, Moving.out_ofAlgebra]

/-- Weil transfer, defined on all signed classes. -/
def norm : CH0 p → CH0 W := chow b p j (relativeNorm b p j)

/-- Lemma 4.1(i), with the action on every representative specified. -/
theorem lemma_4_1_i :
    ∃ w : CH0 p → CH0 W, ∀ z, w (CH0.mk p z) = CH0.mk W (transfer b p j z) :=
  ⟨norm b p j, fun _ => rfl⟩

/-- Lemma 4.1(ii). -/
theorem lemma_4_1_ii (x : CH0 p) :
    CH0.degree W (norm b p j x) = CH0.degree p x ^ Module.finrank k K :=
  degree_chow b p j (relativeNorm b p j) x

/-- Lemma 4.1(iii), in witness form, also valid when N is zero. -/
theorem lemma_4_1_iii (x y : CH0 p) (N : ℕ) :
    ∃ c : CH0 W, norm b p j (x + N • y) - norm b p j x = N • c :=
  chow_congr b p j (relativeNorm b p j) x y N

theorem norm_rational (x : RationalPoint p) :
    norm b p j (RationalPoint.cls p x) = RationalPoint.cls W (rational b p j x) :=
  chow_rational b p j (relativeNorm b p j) x

section
variable {I : Type} [Fintype I] {F : I → Type} [∀ i, Field (F i)]
  [∀ i, CharZero (F i)] [∀ i, Algebra L (F i)] [∀ i, Algebra K (F i)]
  [∀ i, Module.Finite L (F i)] (A : TensorFactors k K L F)
  {υ τ : I → Type} [∀ i, Fintype (υ i)] [∀ i, DecidableEq (υ i)]
  (c : ∀ i, Module.Basis (υ i) L (F i))
  (u : ∀ i, ZeroCycle.extended (F i) p ⟶ Proj (MvPolynomial.homogeneousSubmodule (τ i) (F i)))
  [∀ i, IsClosedImmersion (u i)]

/-- Lemma 4.1(iv) for any specified decomposition of the tensor algebra.
The exterior product takes values in the Chow group of the representing
scheme via its product universal property over L. -/
theorem lemma_4_1_iv (x : CH0 p) :
    CH0.scalarExtension L W (norm b p j x) =
      (A.schemeProduct b p j c u).product (fun i =>
        norm (c i) (ZeroCycle.structureMap (F i) p) (u i) (CH0.scalarExtension (F i) p x)) :=
  A.chow_baseChange b p j c u (relativeNorm b p j)
    (fun i => relativeNorm (c i) _ (u i)) x

end

omit [CharZero K] in
theorem factorNorm (L : Type) [Field L] [CharZero L] : FactorNorm L p := by
  intro E _ _ _ _ _ d u _
  exact relativeNorm _ _ u

attribute [local instance] rightFactor factorCharZero

theorem norm_localPoint (hp : ProjectiveOver p) (z : CH0 p)
    (x : ∀ i : Factor k L K, RationalPoint (ZeroCycle.structureMap (FactorField k L K i) p))
    (n : ℕ) (hx : ∀ i, ModN.mkQ n (CH0.scalarExtension (FactorField k L K i) p z) =
      ModN.mkQ n (RationalPoint.cls _ (x i))) :
    ModN.mkQ n (CH0.scalarExtension L W (norm b p j z)) =
      ModN.mkQ n (RationalPoint.cls (ZeroCycle.structureMap L W) (localPoint b p j x)) :=
  localPoint_congr b p j (relativeNorm b p j) hp (factorNorm p L) z x n hx

end ConjectureE.Transfer.Weil
