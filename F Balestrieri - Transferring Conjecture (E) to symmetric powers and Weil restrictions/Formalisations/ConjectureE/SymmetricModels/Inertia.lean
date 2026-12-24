import ConjectureE.SymmetricModels.Valuation

/-! # The unramifiedness test at divisors of a finite splitting field -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open IsLocalRing
open DivisionTheory.Division

theorem divisor_inertia [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Algebra A B] [IsFractionRing A B]
    (p : Y ⟶ space k) [IsProper p] (f : T ⟶ Y) [IsFinite f] [Etale f]
    (a : space B ⟶ T) (c : k →+* A)
    (h : a ≫ f ≫ p = spec ((algebraMap A B).comp c))
    (q : Ideal A) [q.IsPrime] (hq : q.height = 1)
    (τ : A →+* A) (σ : B →+* B)
    (ht : ∀ x : A, τ x - x ∈ q)
    (hc : ∀ x, τ (c x) = c x)
    (he : ∀ x, algebraMap A B (τ x) = σ (algebraMap A B x))
    (ha : spec σ ≫ a ≫ f = a ≫ f) :
    spec σ ≫ a = a := by
  let V := Localization.AtPrime q
  haveI := normal_dvr q hq
  obtain ⟨_,_,_⟩ := GeometricCohomology.Ramification.local_fraction q B
  have hm : q.primeCompl ≤ Submonoid.comap τ q.primeCompl := by
    intro x hx h'
    exact hx (show x ∈ q by simpa using q.sub_mem (show τ x ∈ q from h') (ht x))
  let t : V →+* V := IsLocalization.map V τ hm
  let d := (algebraMap A V).comp c
  refine trait_inertia p f a (spec d) ?_ t σ (residue V) ?_ ?_ ?_ ha
  · rw [h,spec_comp,IsScalarTower.algebraMap_eq A V B]
    rfl
  · rw [spec_comp]
    congr 1
    ext x
    change t (algebraMap A V (c x)) = algebraMap A V (c x)
    unfold t
    rw [IsLocalization.map_eq,hc]
  · apply IsLocalization.ringHom_ext q.primeCompl
    ext x
    change algebraMap V B (t (algebraMap A V x)) = σ (algebraMap V B (algebraMap A V x))
    unfold t
    rw [IsLocalization.map_eq,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,he]
  · apply IsLocalization.ringHom_ext q.primeCompl
    ext x
    change residue V (t (algebraMap A V x)) = residue V (algebraMap A V x)
    unfold t
    rw [IsLocalization.map_eq,← sub_eq_zero,← map_sub,← map_sub,residue_eq_zero_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff V q]
    exact ht x

end
end ConjectureE.Symmetric
