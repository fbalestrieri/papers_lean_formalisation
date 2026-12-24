import ConjectureE.SheafLift.ChartDefect
import ConjectureE.Tsen.RationalConstants

/-! # The constant polynomial chart inside a normalization -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal NormalOpen Polynomial
open scoped TensorProduct nonZeroDivisors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]

theorem localize_into (u : A →ₐ[R] B) (v : A) (hv : IsUnit (u v))
    (inj : Function.Injective u) :
    ∃ m : Localization.Away v →ₐ[R] B, Function.Injective m ∧
      ∀ p : A, m (algebraMap A _ p) = u p := by
  let S := Localization.Away v
  let g : S →+* B := IsLocalization.Away.lift v (g := u.toRingHom) hv
  have he (p : A) : g (algebraMap A S p) = u p := IsLocalization.Away.lift_eq _ _ _
  let m : S →ₐ[R] B := ⟨g,fun x => by
    change g (algebraMap R S x) = _
    rw [IsScalarTower.algebraMap_apply R A S,he,u.commutes]⟩
  refine ⟨m,?_,he⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj v x
  have hz : y = 0 := inj (by
    rw [map_zero,← he,← hy,map_mul]
    change m x * _ = 0
    rw [hx,zero_mul])
  rw [hz,map_zero] at hy
  exact ((IsLocalization.Away.algebraMap_isUnit (S := S) v).pow n).mul_right_cancel
    (hy.trans (zero_mul _).symm)

theorem surj_of_integral (u : A →ₐ[R] B) (inj : Function.Injective u)
    (hi : u.toRingHom.IsIntegral) :
    Function.Surjective (PrimeSpectrum.comap u.toRingHom) := by
  letI : Algebra A B := u.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral A B := algebraMap_isIntegral_iff.mp hi
  intro P
  obtain ⟨Q,_,hQ,eq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal (⊥ : Ideal B)
    (fun x hx => by
      have e : x = 0 := inj ((show u x = 0 from hx).trans (map_zero u).symm)
      rw [e]; exact Ideal.zero_mem _)
  exact ⟨⟨Q,hQ⟩,PrimeSpectrum.ext eq⟩

attribute [local instance] Polynomial.algebra field_etale constants_etale

variable {k K F M : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [Field F] [Algebra k F] [Algebra k[X] F] [IsScalarTower k k[X] F] [IsFractionRing k[X] F]
    [Field M] [Algebra k M] [Algebra k[X] M] [Algebra F M]
    [IsScalarTower k F M] [IsScalarTower k[X] F M] [IsScalarTower k k[X] M]

include F in
theorem constants_map (j : K →ₐ[k] M) (r : k[X]) :
    ∃ f : K[X] →ₐ[k[X]] chart M r, Function.Injective f ∧ ∀ x : K, (f (C x)).val = j x := by
  letI : Algebra K M := j.toRingHom.toAlgebra
  haveI : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  let u := aeval (Tsen.param k F M) (R := K)
  have he (p : k[X]) : u (algebraMap k[X] K[X] p) = algebraMap k[X] M p := by
    change aeval (Tsen.param k F M) (p.map (algebraMap k K)) = _
    rw [aeval_map_algebraMap,Tsen.param_eval,IsScalarTower.algebraMap_apply k[X] F M]
  let g : K[X] →ₐ[k[X]] M := ⟨u.toRingHom,he⟩
  have mem (p : K[X]) : u p ∈ chart M r := by
    have ht : Tsen.param k F M ∈ chart M r := by
      rw [Tsen.param,← IsScalarTower.algebraMap_apply]
      exact (chart M r).algebraMap_mem _
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | monomial n x =>
      unfold u
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
      have h := (Algebra.IsIntegral.isIntegral (R := k) x).map j
      exact mul_mem (NormalOpen.mem _ _ h.tower_top) (pow_mem ht n)
  exact ⟨g.codRestrict _ mem,fun x y e => Tsen.param_inj k F M K
    (congrArg (fun z : chart M r => z.val) e),fun x => aeval_C _ x⟩

include F in
theorem constants_cover (j : K →ₐ[k] M) (r : k[X]) (hr : r ≠ 0) :
    ∃ m : Localization.Away (algebraMap k[X] K[X] r) →ₐ[k[X]] chart M r,
      Function.Surjective (PrimeSpectrum.comap m.toRingHom) ∧
        ∀ g : fixes F m, ∀ x : K, g.val (j x) = j x := by
  let v := algebraMap k[X] K[X] r
  let S := Localization.Away v
  haveI := faithful (R := k[X]) F M
  obtain ⟨f,hf,hc⟩ := constants_map (F := F) j r
  have hu : IsUnit (f v) := by
    unfold v
    rw [f.commutes]
    exact NormalOpen.unit M r hr
  obtain ⟨m,hm,he⟩ := localize_into f v hu hf
  letI : Algebra S (chart M r) := m.toRingHom.toAlgebra
  haveI : IsScalarTower k[X] S (chart M r) := IsScalarTower.of_algebraMap_eq'
    m.comp_algebraMap.symm
  have hi : Algebra.IsIntegral S (chart M r) := integral_over M r (by
    rw [IsScalarTower.algebraMap_apply k[X] K[X] S]
    exact IsLocalization.Away.algebraMap_isUnit v)
  refine ⟨m,surj_of_integral m hm (algebraMap_isIntegral_iff.mpr hi),fun g x => ?_⟩
  have e : (m (algebraMap K[X] S (C x))).val = j x := by rw [he,hc]
  exact (congrArg g.val e.symm).trans ((g.property _).trans e)

end
end ConjectureE.SheafLift
