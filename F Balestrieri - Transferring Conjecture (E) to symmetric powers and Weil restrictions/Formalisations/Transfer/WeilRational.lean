import Transfer.WeilProduct

/-! # Nonnegative coefficients and the transfer of a rational point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil ConjectureEGeometry.WeilEvaluation
open ConjectureEGeometry.ZeroCycles (extensionStructure extensionProjection rationalClosedPoint)
open ConjectureE.Weil
open FreeAbelianGroup (coeff)
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000
attribute [local instance] MvPolynomial.gradedAlgebra

open ZeroCycle (effective point sectionCycle)
variable {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  [Module.Finite k K] {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "W" => structureMap b p (i := j)
local notation "ε" => evaluation b p (i := j)

/-- The k-point corresponding to a K-point by the universal property. -/
def rational (x : RationalPoint p) : RationalPoint W :=
  (pointsEquiv b p (i := j) (𝟙 _)).symm
    ⟨extensionStructure K (𝟙 _) ≫ x.val, by rw [Category.assoc,x.property,Category.comp_id]⟩

omit [CharZero k] [Module.Finite k K] in
theorem rational_eval (x : RationalPoint p) :
    relativeMap K W (rational b p j x).val (rational b p j x).property ≫ ε =
      extensionStructure K (𝟙 _) ≫ x.val :=
  congrArg Subtype.val ((pointsEquiv b p (i := j) (𝟙 _)).apply_symm_apply _)

variable {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

def geometricRational (x : RationalPoint p) : Points W Ω :=
  ⟨ZeroCycle.toBase k Ω ≫ (rational b p j x).val,by
    rw [Category.assoc,(rational b p j x).property,Category.comp_id]⟩

theorem tuple_rational (x : RationalPoint p) (a : K →ₐ[k] Ω) :
    (tuple b p j (geometricRational b p j x) a).val = fieldMap a ≫ x.val := by
  let U := rational b p j x
  let u := pullback.lift (ZeroCycle.toBase k Ω) (fieldMap a)
    (show ZeroCycle.toBase k Ω ≫ 𝟙 _ = fieldMap a ≫ ZeroCycle.toBase k K by
      rw [Category.comp_id]; exact (fieldMap_over a).symm)
  have he : insert b p j (geometricRational b p j x) a =
      u ≫ relativeMap K W U.val U.property := by
    apply pullback.hom_ext
    · change _ = (_ ≫ _) ≫ extensionProjection K W
      rw [Category.assoc,relativeMap_projection]
      exact (pullback.lift_fst ..).trans (pullback.lift_fst_assoc ..).symm
    · change _ = (_ ≫ _) ≫ extensionStructure K W
      rw [Category.assoc,relativeMap_structure]
      exact (pullback.lift_snd ..).trans (pullback.lift_snd ..).symm
  rw [tuple_apply,he,Category.assoc,rational_eval]
  exact pullback.lift_snd_assoc ..

variable [IsProper p]

theorem coeff_nonneg_transfer {z : ZeroCycle X} (hz : z ∈ effective X)
    (x : ClosedPoint (gluedScheme b p (i := j))) :
    0 ≤ coeff x (transfer b p j z) := by
  let D := projective (Ω := AlgebraicClosure k) b p j
  obtain ⟨y,rfl⟩ := D.target.onto x
  rw [transfer,Splitting.coeff_cycle]
  exact Finset.prod_nonneg fun _ _ => ZeroCycle.coeff_nonneg hz _

/-- Karpenko's rational-point identity, used in Proposition 4.2 and §6. -/
theorem transfer_section (x : RationalPoint p) :
    transfer b p j (sectionCycle p x.val x.property) =
      sectionCycle W (rational b p j x).val (rational b p j x).property := by
  classical
  let U := rational b p j x
  let D := projective (Ω := AlgebraicClosure k) b p j
  let v := geometricRational (Ω := AlgebraicClosure k) b p j x
  have hv : rationalClosedPoint W U.val U.property = D.target.proj v :=
    Subtype.ext (congrArg U.val (Subsingleton.elim _ _))
  symm
  apply ZeroCycle.degree_rigid W
  · rw [degree_transfer,ZeroCycle.degree_sectionCycle,ZeroCycle.degree_sectionCycle,one_pow]
  rw [RationalPoint.section_point,RationalPoint.section_point]
  intro y
  change coeff y (point (rationalClosedPoint W U.val U.property)) ≤
    coeff y (transfer b p j (point (rationalClosedPoint p x.val x.property)))
  rw [ZeroCycle.coeff_point]
  split
  · next hy =>
      rw [← hy,hv,transfer,Splitting.coeff_cycle]
      apply le_of_eq
      symm
      refine Finset.prod_eq_one fun a _ => ?_
      rw [ZeroCycle.coeff_point,if_pos]
      apply Subtype.ext
      change x.val (IsLocalRing.closedPoint K) =
        (tuple b p j v a).val (IsLocalRing.closedPoint (AlgebraicClosure k))
      rw [show v = _ from rfl,tuple_rational]
      exact congrArg x.val (Subsingleton.elim _ _)
  · exact coeff_nonneg_transfer b p j (ZeroCycle.effective_point _) y

end ConjectureE.Transfer.Weil
