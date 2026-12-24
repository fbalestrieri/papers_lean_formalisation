import ConjectureE.ComparisonTheory.CurveLine

/-! # Étale uniformizers of normal curves over the complex numbers -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

open Polynomial IsLocalRing
variable {A R : Type} [CommRing A] [CommRing R] [Algebra ℂ A]

theorem nonconstant [IsDomain A] {t : A} (ht : t ≠ 0) (x : A →ₐ[ℂ] ℂ)
    (hx : x t = 0) : Transcendental ℂ t := by
  intro h
  have H := h.isIntegral
  have hq : (minpoly ℂ t).leadingCoeff = 1 := minpoly.monic H
  have he : (minpoly ℂ t).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible ℂ
    (minpoly.irreducible H)
  have f : aeval t (minpoly ℂ t) = 0 := minpoly.aeval ℂ t
  rw [eq_X_add_C_of_degree_eq_one he,hq,C_1,one_mul,aeval_add,aeval_X,aeval_C] at f
  have g := congrArg x f
  rw [map_add,hx,zero_add,x.commutes,map_zero] at g
  change (minpoly ℂ t).coeff 0 = 0 at g
  rw [g,map_zero,add_zero] at f
  exact ht f

theorem etale_generator [Algebra ℂ R] [Algebra R A] [IsScalarTower ℂ R A]
    [Algebra.FiniteType ℂ A] [IsNoetherianRing R] [Module.Flat R A]
    (x : A →ₐ[ℂ] ℂ) (q : Ideal A) [q.IsMaximal] (hq : q = RingHom.ker x.toRingHom)
    (r : R) (hr : algebraMap R A r ∈ q)
    (hm : maximalIdeal (Localization.AtPrime q) =
      Ideal.span {algebraMap A (Localization.AtPrime q) (algebraMap R A r)}) :
    ∃ f ∉ q, Algebra.Etale R (Localization.Away f) := by
  let p := q.under R
  letI := Localization.AtPrime.algebraOfLiesOver p q
  haveI : Algebra.FiniteType R A := .of_restrictScalars_finiteType ℂ R A
  haveI : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Module.Finite p.ResidueField q.ResidueField := by
    refine Module.Finite.of_surjective (Algebra.linearMap p.ResidueField q.ResidueField) ?_
    intro z
    obtain ⟨a,rfl⟩ := q.algebraMap_residueField_surjective z
    refine ⟨algebraMap R p.ResidueField (algebraMap ℂ R (x a)),?_⟩
    rw [Algebra.linearMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R A q.ResidueField,← IsScalarTower.algebraMap_apply ℂ R A,
      ← sub_eq_zero,← map_sub,Ideal.algebraMap_residueField_eq_zero,hq]
    change x (_ - a) = 0
    rw [map_sub,x.commutes]
    exact sub_self _
  haveI : CharZero p.ResidueField := by
    refine ⟨fun i j e => Nat.cast_injective (R := ℂ) ((algebraMap ℂ p.ResidueField).injective ?_)⟩
    rw [map_natCast,map_natCast];exact e
  haveI : Algebra.IsUnramifiedAt R q := by
    refine (Algebra.isUnramifiedAt_iff_map_eq R p q).mpr ⟨inferInstance,le_antisymm ?_ ?_⟩
    · refine Ideal.map_le_iff_le_comap.mpr fun b hb => ?_
      rw [Ideal.mem_comap,IsScalarTower.algebraMap_apply R A,
        IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _]
      exact hb
    rw [hm,Ideal.span_singleton_le_iff_mem,← IsScalarTower.algebraMap_apply R A]
    exact Ideal.mem_map_of_mem _ (show r ∈ p from hr)
  haveI := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat (R := R) q
  exact Algebra.exists_etale_of_isEtaleAt q

omit [Algebra ℂ A] in
theorem parameter [IsDomain A] (q : Ideal A) [q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime q)] :
    ∃ t : A, t ≠ 0 ∧ t ∈ q ∧
      maximalIdeal (Localization.AtPrime q) = Ideal.span {algebraMap A (Localization.AtPrime q) t} := by
  let B := Localization.AtPrime q
  obtain ⟨z,hz⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨⟨t,u⟩,he⟩ := IsLocalization.surj q.primeCompl z
  have hh : IsUnit (algebraMap A B u.val) := IsLocalization.map_units _ u
  have h : maximalIdeal B = Ideal.span {algebraMap A B t} :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hz).trans
      (Ideal.span_singleton_eq_span_singleton.mpr ⟨hh.unit,he⟩)
  refine ⟨t,fun ht => ?_,?_,h⟩
  · have H : z * algebraMap A B u.val = algebraMap A B t := he
    rw [ht,map_zero] at H
    exact mul_ne_zero hz.ne_zero hh.ne_zero H
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff B q t,h]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem etale_parameter [IsDomain A] [IsDedekindDomain A] [Algebra.FiniteType ℂ A]
    (x : A →ₐ[ℂ] ℂ) (q : Ideal A) [q.IsMaximal] (hq : q = RingHom.ker x.toRingHom)
    (hn : q ≠ ⊥) :
    ∃ (f t : A), f ∉ q ∧ x t = 0 ∧ Etale (sp (algebraMap A (Localization.Away f)) ≫
      sp (aeval (R := ℂ) t).toRingHom) := by
  haveI : IsDiscreteValuationRing (Localization.AtPrime q) :=
    @IsDedekindDomainDvr.is_dvr_at_nonzero_prime A _ inferInstance inferInstance q hn inferInstance
  obtain ⟨t,ht,ht',hm⟩ := parameter q
  have hx : x t = 0 := by rw [hq] at ht'; exact ht'
  letI : Algebra (Polynomial ℂ) A := (aeval (R := ℂ) t).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (Polynomial ℂ) A :=
    IsScalarTower.of_algebraMap_eq' (aeval (R := ℂ) t).comp_algebraMap.symm
  haveI : Module.IsTorsionFree (Polynomial ℂ) A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (transcendental_iff_injective.mp (nonconstant ht x hx))
  have he : algebraMap (Polynomial ℂ) A Polynomial.X = t := aeval_X t
  obtain ⟨f,hf,h⟩ := etale_generator x q hq (Polynomial.X : Polynomial ℂ)
    (he.symm ▸ ht') (by rw [he];exact hm)
  refine ⟨f,t,hf,hx,?_⟩
  rw [sp_comp]
  have hc : (algebraMap A (Localization.Away f)).comp (aeval (R := ℂ) t).toRingHom =
      algebraMap (Polynomial ℂ) (Localization.Away f) :=
    (IsScalarTower.algebraMap_eq _ A _).symm
  rw [hc]
  exact (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom _)).mpr (RingHom.etale_algebraMap.mpr h)

end
end ConjectureE.ComparisonTheory.Curve
