import ConjectureE.GeometricCohomology.Restriction.StableLocalization

/-! # Extending a derivation along a formally étale map -/

namespace ConjectureE.ComparisonTheory.Branch
noncomputable section

open GeometricCohomology GeometricCohomology.Lefschetz
open scoped nonZeroDivisors TensorProduct KaehlerDifferential

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

variable {ι k : Type} [Field k] {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {K L : Type} [Field K] [Field L]

open KaehlerDifferential

theorem lift_etale [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [Algebra.FormallyEtale R S] (δ : Derivation k R R) :
    ∃ d : Derivation k S S, ∀ x, d (algebraMap R S x) = algebraMap R S (δ x) := by
  let f := (Algebra.linearMap R S).comp δ.liftKaehlerDifferential
  let l := (LinearMap.liftBaseChange S f).comp
    (tensorKaehlerEquivOfFormallyEtale k R S).symm.toLinearMap
  refine ⟨l.compDer (D k S),fun x => ?_⟩
  change (LinearMap.liftBaseChange S f)
    ((tensorKaehlerEquivOfFormallyEtale k R S).symm (D k S (algebraMap R S x))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,one_smul]
  exact congrArg (algebraMap R S) (Derivation.liftKaehlerDifferential_comp_D ..)

theorem lift_local [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (M : Submonoid R) [IsLocalization M S] (δ : Derivation k R R) :
    ∃ d : Derivation k S S, ∀ x, d (algebraMap R S x) = algebraMap R S (δ x) := by
  haveI : Algebra.FormallyEtale R S := .of_isLocalization M
  exact lift_etale δ

end
end ConjectureE.ComparisonTheory.Branch
