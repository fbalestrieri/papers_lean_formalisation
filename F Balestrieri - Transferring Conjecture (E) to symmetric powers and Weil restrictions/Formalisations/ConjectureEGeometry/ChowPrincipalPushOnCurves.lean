import ConjectureEGeometry.ChowPrincipalPush
import ConjectureEGeometry.ChowGroup
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Field

/-! # Principal divisors on affine Dedekind curves

Identify the fraction field of the domain with the scheme function field. The
ideal factor cycle of a nonzero fraction then realizes its principal divisor
on the curve.
-/
open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.ChowPrincipalNorm
open ZeroCycles PrincipalOrders Chow
noncomputable section
universe u
variable (R : Type u) [CommRing R] [IsDomain R] [IsDedekindDomain R]

/-- The affine integral curve of a one-dimensional Dedekind domain. -/
def specCurve (dimR : ringKrullDim R = 1) : Curve.{u} where
  scheme := Spec (.of R)
  dimension := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans dimR

private local instance specFunctionAlgebra : Algebra R (Spec (.of R)).functionField :=
  AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of R)
private local instance specFractionRing : IsFractionRing R (Spec (.of R)).functionField :=
  AlgebraicGeometry.functionField_isFractionRing_of_affine (.of R)
private local instance specStalkAlgebra (x : PrimeSpectrum R) : Algebra R ((Spec (.of R)).presheaf.stalk x) :=
  StructureSheaf.stalkAlgebra R x

/-- Canonical identification of the fraction field with the scheme function field. -/
abbrev specField := FractionRing.algEquiv R (Spec (.of R)).functionField

omit [IsDedekindDomain R] in
private theorem stalkScalars (x : PrimeSpectrum R) :
    IsScalarTower R ((Spec (.of R)).presheaf.stalk x) (Spec (.of R)).functionField := by
  apply IsScalarTower.of_algebraMap_eq'
  change (StructureSheaf.toStalk R _).hom = _
  change _ = (StructureSheaf.toStalk R x ≫ (structurePresheafInCommRingCat R).stalkSpecializes _).hom
  unfold StructureSheaf.toStalk
  rw [Category.assoc]
  have h : genericPoint (Spec (.of R)) ⤳ x := (genericPoint_spec (Spec (.of R))).specializes trivial
  exact congrArg (fun m => (CommRingCat.ofHom (algebraMap R _) ≫ m).hom)
    ((structurePresheafInCommRingCat R).germ_stalkSpecializes (U := ⊤) trivial h).symm

/-- The geometric principal divisor on Spec R agrees with the ideal factor
cycle for the corresponding rational function, at every closed point. -/
theorem realize_principal_eq_divisor (dimR : ringKrullDim R = 1) (g : (FractionRing R)ˣ) :
    realize R (principal R g) = principalDivisor (specCurve R dimR) (Units.map (specField R).toMonoidHom g) := by
  apply (FreeAbelianGroup.equivFinsupp _).injective
  ext x
  change FreeAbelianGroup.coeff x (realize R (principal R g)) = _
  rw [coeff_realize]
  refine Eq.trans ?_ (principalDivisor_coeff (specCurve R dimR) _ x).symm
  let p := (x.val : PrimeSpectrum R).asIdeal
  haveI : p.IsPrime := (x.val : PrimeSpectrum R).isPrime
  have hp : p.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp x.property
  have nz : p ≠ ⊥ := by
    intro eq
    have h₀ := ringKrullDim_eq_zero_of_isField (Ring.isField_iff_maximal_bot.mpr (eq ▸ hp))
    rw [dimR] at h₀
    exact one_ne_zero h₀
  let T := (Spec (.of R)).presheaf.stalk x.val
  haveI : IsLocalization.AtPrime T p := StructureSheaf.IsLocalization.to_stalk R x.val
  haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R nz T
  haveI := stalkScalars R x.val
  obtain ⟨a,b,hb₀,rep⟩ := IsFractionRing.div_surjective R g.val
  have ha : a ≠ 0 := fun h => g.ne_zero (by simpa [h] using rep.symm)
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₀
  have inj := IsLocalization.injective T p.primeCompl_le_nonZeroDivisors
  have compat (r : R) : specField R (algebraMap R (FractionRing R) r) =
      algebraMap T (Spec (.of R)).functionField (algebraMap R T r) :=
    ((specField R).commutes r).trans (IsScalarTower.algebraMap_apply R T _ _)
  have rep' := congrArg (specField R) rep
  rw [map_div₀, compat, compat] at rep'
  rw [principal_of_div R a b ha hb rep, map_sub, coeff_factorCycle_eq_ord (S := T) p a ha,
    coeff_factorCycle_eq_ord (S := T) p b hb]
  change _ = WithZero.log (Ring.ordFrac T (specField R g.val))
  rw [← rep', PrincipalBaseChange.log_ordFrac_div (by simpa only [map_zero] using inj.ne ha)
    (by simpa only [map_zero] using inj.ne hb)]

end
end ConjectureEGeometry.ChowPrincipalNorm
