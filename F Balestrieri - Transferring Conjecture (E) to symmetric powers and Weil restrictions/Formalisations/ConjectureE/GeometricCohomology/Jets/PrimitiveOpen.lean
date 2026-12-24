import ConjectureE.GeometricCohomology.Jets.Divisor

/-! # Integral primitive generators on a principal affine open -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Polynomial
open scoped nonZeroDivisors
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {A B R : Type}
  [CommRing A] [CommRing B] [CommRing R] {ι : Type} {n m d r : ℕ}

namespace Analytification.Connected
variable {F : Type} [Field F] [IsDomain R] [IsDomain A]

open scoped Algebra

omit [IsDomain A] in
theorem uniform_multiplier [Algebra R A] [Module.Finite R A] (N : Submodule R A)
    (h : ∀ z : A, ∃ d : R, d ≠ 0 ∧ d • z ∈ N) :
    ∃ d : R, d ≠ 0 ∧ ∀ z : A, d • z ∈ N := by
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := R) (M := A)
  choose d hd he using h
  let D := ∏ z ∈ s, d z
  refine ⟨D,Finset.prod_ne_zero_iff.mpr (fun z _ => hd z),fun z => ?_⟩
  have hz : z ∈ Submodule.span R (s : Set A) := hs.symm ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e,he'⟩ : d x ∣ D := Finset.dvd_prod_of_mem _ hx
    rw [he',mul_comm,mul_smul]
    exact N.smul_mem _ (he _)
  | zero => rw [smul_zero]; exact N.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact N.smul_mem _ hx

section

variable [Algebra R A] [Algebra R F] [Algebra A K] [Algebra R K] [Algebra F K]
    [IsScalarTower R A K] [IsScalarTower R F K]
    [IsFractionRing R F] [IsFractionRing A K]

omit [IsDomain A] in
theorem clear_fraction (x z : A) (u : F[X])
    (hu : aeval (algebraMap A K x) u = algebraMap A K z) :
    ∃ d : R, d ≠ 0 ∧ d • z ∈ (Algebra.adjoin R ({x} : Set A)).toSubmodule := by
  obtain ⟨d,hd,hd'⟩ := IsLocalization.integerNormalization_spec R⁰ u
  refine ⟨d,nonZeroDivisors.ne_zero hd,?_⟩
  change d • z ∈ Algebra.adjoin R ({x} : Set A)
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨IsLocalization.integerNormalization R⁰ u,?_⟩
  change aeval x (IsLocalization.integerNormalization R⁰ u) = _
  apply IsFractionRing.injective A K
  rw [← aeval_algebraMap_apply,← aeval_map_algebraMap F,hd',
    AlgHom.map_smul_of_tower,hu]
  exact (map_smul (IsScalarTower.toAlgHom R A K) d z).symm

end

theorem primitive_generator (R A : Type) [CommRing R] [CommRing A] [IsDomain R]
    [IsDomain A] [CharZero R] [Algebra R A] [FaithfulSMul R A] [Module.Finite R A] :
    ∃ (y : A) (d : R), d ≠ 0 ∧ ∀ z : A, ∃ u : R[X], aeval y u = d • z := by
  let F := FractionRing R
  let K := FractionRing A
  haveI : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((IsFractionRing.injective A K).comp (FaithfulSMul.algebraMap_injective R A))
  letI : Algebra F K := FractionRing.liftAlgebra R K
  haveI : FiniteDimensional F K := Module.Finite.of_isLocalization R A R⁰
  obtain ⟨x,hx⟩ := Field.exists_primitive_element F K
  obtain ⟨⟨y,b⟩,hy⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid A R⁰) x
  obtain ⟨a,ha,e⟩ := b.property
  have he : x * algebraMap F K (algebraMap R F a) = algebraMap A K y := by
    rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply R A K,e]
    exact hy
  let L := IntermediateField.adjoin F ({algebraMap A K y} : Set K)
  have hL : L = ⊤ := by
    refine eq_top_iff.mpr (hx ▸ ?_)
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have hu : algebraMap F K (algebraMap R F a) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap F K).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.ne_zero ha))
    rw [(eq_div_iff hu).mpr he]
    exact L.div_mem (IntermediateField.mem_adjoin_simple_self _ _) (L.algebraMap_mem _)
  have hw (z : A) : algebraMap A K z ∈ (aeval (R := F) (algebraMap A K y)).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval,
      ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite F _)]
    change algebraMap A K z ∈ L
    rw [hL]
    exact IntermediateField.mem_top
  obtain ⟨d,hd,hz⟩ := uniform_multiplier (Algebra.adjoin R ({y} : Set A)).toSubmodule
    (fun z => let ⟨u,hu⟩ := hw z; clear_fraction y z u hu)
  refine ⟨y,d,hd,fun z => ?_⟩
  have H := hz z
  change d • z ∈ Algebra.adjoin R ({y} : Set A) at H
  rwa [Algebra.adjoin_singleton_eq_range_aeval] at H

omit [IsDomain A] [IsDomain R] in
theorem separable_specialization {p u v : R[X]} {d : R}
    (h : u * p + v * p.derivative = C d) (e : R →+* K) (he : e d ≠ 0) :
    (p.map e).Separable := by
  have H := congrArg (Polynomial.map e) h
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,← derivative_map,map_C] at H
  refine ⟨C (e d)⁻¹ * u.map e,C (e d)⁻¹ * v.map e,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,H,← _root_.map_mul,inv_mul_cancel₀ he,_root_.map_one]

theorem generator_open (R A : Type) [CommRing R] [CommRing A] [IsDomain R]
    [IsDomain A] [CharZero R] [Algebra R A] [FaithfulSMul R A] [Module.Finite R A]
    [IsIntegrallyClosed R] [Module.IsTorsionFree R A] (K : Type) [Field K] :
    ∃ (y : A) (d : R), d ≠ 0 ∧ (∀ z : A, ∃ u : R[X], aeval y u = d • z) ∧
      ∀ e : R →+* K, e d ≠ 0 → ((minpoly R y).map e).Separable := by
  obtain ⟨y,d,hd,hu⟩ := primitive_generator R A
  let P := minpoly R y
  have hy := Algebra.IsIntegral.isIntegral (R := R) y
  have hD : aeval y P.derivative ≠ 0 := by
    intro hz
    have H := minpoly.isIntegrallyClosed_dvd hy hz
    have hn : P.natDegree ≠ 0 := (minpoly.natDegree_pos hy).ne'
    exact (natDegree_derivative_lt hn).not_ge (natDegree_le_of_dvd H
      (mt natDegree_eq_zero_of_derivative_eq_zero hn))
  obtain ⟨a,ha,z,hz⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) (aeval y P.derivative)
    ).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hD)
  obtain ⟨v,hv⟩ := hu z
  have he : aeval y (C (d*a) - v * P.derivative) = 0 := by
    rw [_root_.map_sub,_root_.map_mul (aeval y),hv,aeval_C,_root_.map_mul,hz,Algebra.smul_def]
    ring
  obtain ⟨u,hP⟩ := minpoly.isIntegrallyClosed_dvd hy he
  refine ⟨y,d*a,mul_ne_zero hd ha,?_,fun e he =>
    separable_specialization (u := u) (v := v) (d := d*a) ?_ e he⟩
  · intro w
    rw [mul_smul]
    exact hu _
  · rw [mul_comm u,← hP,sub_add_cancel]

end Analytification.Connected

end
end ConjectureE.GeometricCohomology.Jet
