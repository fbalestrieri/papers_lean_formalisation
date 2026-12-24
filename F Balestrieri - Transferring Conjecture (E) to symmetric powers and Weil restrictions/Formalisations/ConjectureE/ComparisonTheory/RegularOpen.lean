import ConjectureE.GeometricCohomology.Jets.Divisor
import ConjectureE.NormalOpen.GenericNormalization

/-! # A regular value avoiding a prescribed proper closed subset -/

namespace ConjectureE.ComparisonTheory.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open ConjectureE.Projection
variable {k A D : Type} [Field k] [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    {n : ℕ}

local notation "Poly" i:arg => MvPolynomial (Fin i) k
local notation "evals" => MvPolynomial.aeval (R := k)

variable {ι J : Type} [Fintype ι] [Fintype J]

open scoped nonZeroDivisors
open GeometricCohomology.Jet

theorem algebraic_etale [IsDomain R] [CharZero R] [Algebra R A]
    [IsDomain A] [Algebra.FinitePresentation R A] [Algebra.IsAlgebraic R A]
    (h : Function.Injective (algebraMap R A)) :
    ∃ a : A, a ≠ 0 ∧ Algebra.Etale R (Localization.Away a) := by
  let L := FractionRing A
  let F := FractionRing R
  have hi := (IsFractionRing.injective A L).comp h
  let u : F →+* L := IsFractionRing.lift (g := (algebraMap A L).comp (algebraMap R A)) hi
  letI : Algebra F L := u.toAlgebra
  haveI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun r =>
    (IsScalarTower.algebraMap_apply R A L r).trans (IsFractionRing.lift_algebraMap (K := F)
      (g := (algebraMap A L).comp (algebraMap R A)) hi r).symm
  haveI : Algebra.IsAlgebraic A L := ⟨fun a => (IsFractionRing.isAlgebraic_iff A L L).mpr
    (Algebra.IsAlgebraic.isAlgebraic a)⟩
  haveI : Algebra.IsAlgebraic R L := Algebra.IsAlgebraic.trans R A L
  haveI : Algebra.IsAlgebraic F L := ⟨fun a => (IsFractionRing.isAlgebraic_iff R F L).mp
    (Algebra.IsAlgebraic.isAlgebraic a)⟩
  exact NormalOpen.generically_etale F L

theorem regular_open [Algebra.FiniteType k A] [CharZero k] [IsDomain A] (x : Fin n → A)
    (hd : ringKrullDim A = ↑n) (hx : AlgebraicIndependent k x) :
    ∃ a : A, a ≠ 0 ∧ ∀ (m : Ideal A) [m.IsPrime], a ∉ m →
      ((algebraMap A (Localization.AtPrime m)).comp (evals x).toRingHom).FormallyEtale := by
  let F := evals x
  have ht : Algebra.trdeg k A ≤ Cardinal.mk (Fin n) := by
    rw [dimension_trdeg k A hd]; simp
  have he := hx.isTranscendenceBasis_iff_isAlgebraic.mp
    (hx.isTranscendenceBasis_of_trdeg_le_of_finite ht)
  rw [← MvPolynomial.aeval_range] at he
  letI : Algebra (Poly n) A := F.toAlgebra
  haveI : IsScalarTower k (Poly n) A := IsScalarTower.of_algebraMap_eq fun a => (F.commutes a).symm
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType k (Poly n) A
  haveI := Algebra.FinitePresentation.of_finiteType.mp (inferInstance : Algebra.FiniteType (Poly n) A)
  haveI : Algebra.IsAlgebraic (Poly n) A := by
    constructor
    intro a
    exact IsAlgebraic.of_ringHom_of_comp_eq F.rangeRestrict (RingHom.id A)
      (Algebra.IsAlgebraic.isAlgebraic (R := F.range) a) F.rangeRestrict_surjective
        Function.injective_id rfl
  obtain ⟨a,ha,hu⟩ := algebraic_etale (A := A) (R := Poly n)
    (algebraicIndependent_iff_injective_aeval.mp hx)
  refine ⟨a,ha,fun m _ hm => ?_⟩
  have hm' : Algebra.IsEtaleAt (Poly n) m :=
    (Algebra.basicOpen_subset_etaleLocus_iff (R := Poly n) (f := a)).mpr
      (inferInstance : Algebra.FormallyEtale (Poly n) (Localization.Away a))
      (show (⟨m,inferInstance⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a from hm)
  have hh : (algebraMap (Poly n) (Localization.AtPrime m)).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr hm'
  rw [IsScalarTower.algebraMap_eq (Poly n) A] at hh
  exact hh

end
end ConjectureE.ComparisonTheory.Projection
