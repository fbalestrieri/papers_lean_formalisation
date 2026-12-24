import Transfer.SymmetricMapGraph
import Transfer.WeilNorm

/-! # The Weil counit as a degree-m family over the Weil restriction -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer.SymmetricMap
open ZeroCycle SheafLift Symmetric.Atlas
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k L K F M : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Field K]
    [Field F] [Field M] [Algebra L K] [Module.Finite L K] [Algebra L F]
    {m : ℕ} {X Y S T : Scheme.{0}}

open ConjectureEGeometry.ZeroCycles.Localization (Factor FactorField)
open ConjectureEGeometry.ZeroCycles (extensionProjection extensionStructure)
attribute [local instance] Weil.rightFactor Weil.factorCharZero
variable [Algebra k L] [CharZero K] [Algebra L M] {σ ι : Type} [Fintype ι] [DecidableEq ι]
    (p : X ⟶ space k) (s : Y ⟶ space K)
    (a : Y ⟶ X) (ha : a ≫ p = s ≫ toBase L K ≫ toBase k L)
    (b : Module.Basis ι L K)
    (j : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]
local notation "W" => ProjectiveWeil.structureMap b s (i := j)
local notation "ε" => ProjectiveWeil.evaluation b s (i := j)
local notation "J" => Factor L M K
local notation "B" => FactorField L M K
local notation "C" => Weil.TensorFactors.canonical L K M

def weil : Family p W K where
  eval := ε ≫ a
  comm := by
    rw [Category.assoc,ha,← Category.assoc,ProjectiveWeil.evaluation_over]
    change ZeroCycle.structureMap K W ≫ toBase L K ≫ _ = _
    rw [← Category.assoc,← Category.assoc,ZeroCycle.structureMap,ZeroCycle.projection,
      pullback.condition]

omit [CharZero K] in
theorem factor_test (t : RationalPoint (structureMap M W)) (r : J) :
    (ProjectiveWeil.factorInclusion r ≫ WeilAffine.tensorTest (K := K)
      (Weil.pointEquiv W M t)) ≫ ZeroCycle.projection K W =
        toBase M (B r) ≫ t.val ≫ ZeroCycle.projection M W := by
  let x := Weil.pointEquiv W M t
  change (_ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = _
  rw [Category.assoc,pullback.lift_fst,← Category.assoc]
  exact (C).summand_fst_assoc r x.val

omit [CharZero k] in
/-- After passing to a field over a local tensor factor, the appropriate
sheet of the family is exactly the corresponding component of the tuple. -/
theorem value_factor {Ω : Type} [Field Ω] [Algebra L Ω]
    (x : ∀ r : J, RationalPoint (structureMap (B r) s)) (r : J)
    (e : space Ω ⟶ space (B r)) (v : space Ω ⟶ space M) (he : e ≫ toBase M (B r) = v)
    (hv : (v ≫ (Weil.localPoint b s j x).val ≫ ZeroCycle.projection M W) ≫ W = toBase L Ω) :
    ∃ α : K →ₐ[L] Ω, (weil p s a ha b j).value _ hv α =
      e ≫ (x r).val ≫ ZeroCycle.projection (B r) s ≫ a := by
  let t := Weil.localPoint b s j x
  let f := ProjectiveWeil.factorInclusion r ≫ WeilAffine.tensorTest (K := K)
    (Weil.pointEquiv W M t)
  have hf : (e ≫ f) ≫ ZeroCycle.projection K W = v ≫ t.val ≫ ZeroCycle.projection M W := by
    rw [Category.assoc,factor_test s b j t r,← Category.assoc,he]
  have h : ((e ≫ f) ≫ structureMap K W) ≫ toBase L K = toBase L Ω := by
    rw [Category.assoc (e ≫ f),← show ZeroCycle.projection K W ≫ W =
      structureMap K W ≫ toBase L K from pullback.condition,← Category.assoc,hf]
    exact hv
  obtain ⟨α,hα⟩ := as_algHom _ h
  have H := Weil.localPoint_eval b s j x r
  change ProjectiveWeil.factorInclusion r ≫ _ ≫ ε = _ at H
  rw [← Category.assoc] at H
  refine ⟨α,?_⟩
  let g := pullback.lift _ _ (hv.trans (arrows α).symm)
  have hg : g = e ≫ f := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst ..).trans hf.symm
    exact (pullback.lift_snd ..).trans hα.symm
  change g ≫ ε ≫ a = _
  rw [hg,Category.assoc,← Category.assoc f,show f ≫ ε = _ from H,Category.assoc]

end
end ConjectureE.Transfer.SymmetricMap
