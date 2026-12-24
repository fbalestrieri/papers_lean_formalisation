import Transfer.WeilBaseIdentity
import Transfer.WeilFamilies

/-! # Lemma 4.1(iv) and the local congruence used in Proposition 4.2 -/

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

variable [CharZero k] [CharZero L] [Module.Finite k K] [Fintype I] [∀ i, Module.Finite L (F i)]
  [CharZero K] [∀ i, CharZero (F i)]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p]
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]
  {υ τ : I → Type} [∀ i, Fintype (υ i)] [∀ i, DecidableEq (υ i)]
  (c : ∀ i, Module.Basis (υ i) L (F i))
  (u : ∀ i, ZeroCycle.extended (F i) p ⟶ Proj (MvPolynomial.homogeneousSubmodule (τ i) (F i)))
  [∀ i, IsClosedImmersion (u i)]

local notation "W" => structureMap b p (i := j)
local notation "W'" => ZeroCycle.structureMap L W
local notation "P" => fun i : I => ZeroCycle.structureMap (F i) p

local notation "V" => factorMap p c u
local notation "D" => A.schemeProduct b p j c u

variable (h : RelativeNorm b p j)

/-- Representing the Chow class by a cycle suffices to calculate the
scalar extension. This part requires descent only for the original norm. -/
theorem chow_baseChange_mk (z : ZeroCycle X) :
    CH0.scalarExtension L W (chow b p j h (CH0.mk p z)) =
      (D).product (fun i => CH0.mk (V i)
        (transfer (c i) ((P) i) (u i) (ZeroCycle.baseChange (F i) p z))) := by
  rw [chow_mk,CH0.scalarExtension_mk,SchemeProduct.product_mk,A.transfer_baseChange b p j c u z]

/-- Lemma 4.1(iv) for an arbitrary decomposition of the tensor algebra.
Both sides are in the ordinary Chow group of the same representing scheme. -/
theorem chow_baseChange (hF : ∀ i, RelativeNorm (c i) ((P) i) (u i)) (z : CH0 p) :
    CH0.scalarExtension L W (chow b p j h z) =
      (D).product (fun i => chow (c i) ((P) i) (u i) (hF i)
        (CH0.scalarExtension (F i) p z)) := by
  obtain ⟨w,rfl⟩ := CH0.mk_surjective p z
  exact A.chow_baseChange_mk b p j c u h w

omit [CharZero L] [CharZero k] [Module.Finite k K] [∀ i, Module.Finite L (F i)] [IsProper p] in
theorem projection_tuple (x : ∀ i, RationalPoint ((P) i)) (i : I) :
    ((D).lift (𝟙 _) (fun d => rational (c d) ((P) d) (u d) (x d))).val ≫
      (A.factorProjection b p j c u i).val = (rational (c i) ((P) i) (u i) (x i)).val :=
  (D).lift_proj _ _ _

/-- The simultaneous rational point on the product of the Weil factors. -/
def tuplePoint (x : ∀ i, RationalPoint ((P) i)) : RationalPoint W' :=
  (D).lift (𝟙 _) (fun d => rational (c d) ((P) d) (u d) (x d))

/-- The base-changed norm matches the tuple of local points modulo n.
The congruences use ordinary Chow groups at every place. -/
theorem tuplePoint_congr (hF : ∀ i, RelativeNorm (c i) ((P) i) (u i))
    (z : CH0 p) (x : ∀ i, RationalPoint ((P) i)) (n : ℕ)
    (hx : ∀ i, ModN.mkQ n (CH0.scalarExtension (F i) p z) =
      ModN.mkQ n (RationalPoint.cls ((P) i) (x i))) :
    ModN.mkQ n (CH0.scalarExtension L W (chow b p j h z)) =
      ModN.mkQ n (RationalPoint.cls W' (A.tuplePoint b p j c u x)) := by
  let y (i : I) := rational (c i) ((P) i) (u i) (x i)
  have he := (D).product_sections (A.tuplePoint b p j c u x) y
    (A.projection_tuple b p j c u x)
  rw [A.chow_baseChange b p j c u h hF,← he]
  apply SchemeProduct.product_congr
  intro i
  obtain ⟨w,hw⟩ := (mkQ_eq_iff n _ _).mp (hx i)
  have hz := sub_eq_iff_eq_add.mp hw
  rw [hz,add_comm]
  change ModN.mkQ n (chow _ _ _ _ _) =
    ModN.mkQ n (RationalPoint.cls _ (rational (c i) ((P) i) (u i) (x i)))
  rw [← chow_rational _ _ _ (hF i)]
  exact (mkQ_eq_iff n _ _).mpr (chow_congr _ _ _ (hF i) _ _ _)

end ConjectureE.Transfer.Weil.TensorFactors
