import ConjectureEGeometry.PrincipalBaseChangeBranchStalks
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.Data.ENat.BigOperators

/-! # Comparing orders in finite lattices on a singular curve

For a one-dimensional Noetherian domain A, an A-finite birational overring B
has finite colength over A. Multiplication by a nonzero element then has the
same cokernel length on either lattice. Applied to a numerator and denominator,
this expresses the curve order as a difference of lengths in B, even when A is
singular and the finite overring has several maximal ideals.
-/
open LinearMap AlgebraicGeometry
open scoped nonZeroDivisors
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
universe u v
variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]

/-- A finite module over a one-dimensional Noetherian domain has finite length
if some nonzero scalar annihilates it. -/
theorem finiteLength_of_nonzero_annihilator (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (d : R) (hd : d ≠ 0) (ann : ∀ x : M, d • x = 0) :
    IsFiniteLength R M := by
  classical
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R M
  let J := Ideal.span ({d} : Set R)
  let N := Submodule.pi Set.univ (fun _ : Fin n => J)
  have desc : N ≤ ker f := by
    intro v hv
    choose w hw using fun i => Ideal.mem_span_singleton.mp (hv i (Set.mem_univ _))
    have hv' : v = d • w := funext hw
    rw [mem_ker, hv', map_smul, ann]
  let q := N.liftQ f desc
  have surj : Function.Surjective q := fun z => by
    obtain ⟨v,rfl⟩ := hf z
    exact ⟨N.mkQ v,rfl⟩
  apply IsFiniteLength.of_surjective (f := q) _ surj
  let e := Submodule.quotientPi (fun _ : Fin n => J)
  apply IsFiniteLength.of_injective (f := e.toLinearMap) _ e.injective
  apply Module.length_ne_top_iff.mp
  rw [Module.length_pi_of_fintype]
  apply ENat.sum_ne_top.mpr
  exact fun _ _ => Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hd)

variable (B : Type v) [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra B K]
  [IsFractionRing B K] [IsScalarTower R B K]

include K in
omit [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [IsDomain B] in
/-- Finiteness of the overring supplies one denominator valid for every element. -/
theorem exists_conductor :
    ∃ d : R, d ≠ 0 ∧ ∀ b : B, d • b ∈ (Algebra.linearMap R B).range := by
  let g := (IsScalarTower.toAlgHom R B K).toLinearMap
  obtain ⟨d,hd,clears⟩ := FractionalIdeal.isFractional_of_fg (S := R⁰) (Submodule.fg_range g)
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, fun b => ?_⟩
  obtain ⟨a,ha⟩ := clears (g b) ⟨b,rfl⟩
  refine ⟨a, (IsFractionRing.injective B K) ?_⟩
  change algebraMap B K (algebraMap R B a) = algebraMap B K (d • b)
  rw [← IsScalarTower.algebraMap_apply R B K, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R B K]
  simpa only [Algebra.smul_def] using ha

include K in
omit [IsDomain B] in
/-- Finite birational algebras have finite colength without a normality hypothesis. -/
theorem finite_colength :
    IsFiniteLength R (B ⧸ (Algebra.linearMap R B).range) := by
  obtain ⟨d,hd,h⟩ := exists_conductor (R := R) B K
  apply finiteLength_of_nonzero_annihilator _ d hd
  intro b
  obtain ⟨b,rfl⟩ := (Algebra.linearMap R B).range.mkQ_surjective b
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (h b)

omit [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [IsDomain B] [Module.Finite R B] in
private theorem scalar_range (a : R) :
    (PrincipalBaseChange.times a B).range = (Ideal.span {algebraMap R B a}).restrictScalars R := by
  ext b
  change (∃ z, a • z = b) ↔ b ∈ Ideal.span {algebraMap R B a}
  rw [Ideal.mem_span_singleton]
  exact ⟨fun ⟨z,h⟩ => ⟨z,(Algebra.smul_def a z).symm.trans h |>.symm⟩, fun ⟨z,h⟩ => ⟨z,(Algebra.smul_def a z).trans h.symm⟩⟩

include K in
/-- The order on the original ring is computed by the length over R of the
quotient of the finite overring, retaining all residue-field multiplicities. -/
theorem ord_eq_overring_length (a : R) (ha : a ≠ 0) :
    Ring.ord R a = Module.length R (B ⧸ Ideal.span {algebraMap R B a}) := by
  let j := Algebra.linearMap R B
  have hinj : Function.Injective (algebraMap R B) := by
    intro r s h
    apply IsFractionRing.injective R K
    rw [IsScalarTower.algebraMap_apply R B K, IsScalarTower.algebraMap_apply R B K, h]
  have rhs_inj : Function.Injective (PrincipalBaseChange.times a B) :=
    fun x y h => by
      change a • x = a • y at h
      simp only [Algebra.smul_def] at h
      exact mul_left_cancel₀ (by simpa only [map_zero] using hinj.ne ha) h
  have eq := PrincipalBaseChange.length_coker_of_finite_colength j hinj (finite_colength B K)
    (PrincipalBaseChange.times a R) (PrincipalBaseChange.times a B) rhs_inj
    (by apply LinearMap.ext; intro z; change algebraMap R B (a*z) = a • algebraMap R B z; rw [map_mul, Algebra.smul_def])
  have range₁ : (PrincipalBaseChange.times a R).range = Ideal.span {a} := by
    ext x
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨b,h⟩ => ⟨b,h.symm⟩, fun ⟨b,h⟩ => ⟨b,h.symm⟩⟩
  rw [range₁,scalar_range B a, (Submodule.Quotient.restrictScalarsEquiv R _).length_eq] at eq
  exact eq

end
end ConjectureEGeometry.ChowFiniteOrder
