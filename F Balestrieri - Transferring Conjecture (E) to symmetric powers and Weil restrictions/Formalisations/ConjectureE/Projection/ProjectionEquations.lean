import ConjectureE.Projection.UnramifiedGenerators
import ConjectureE.Projection.PointedProjection

/-! # Local equations for a closed subscheme finite under the projection -/

open IsLocalRing Localization
namespace ConjectureE.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {R A D : Type} [CommRing R] [CommRing A] [CommRing D]

theorem unique_fibre_surjective [Algebra R D] [Module.Finite R D]
    (p : Ideal R) [p.IsPrime] (q : Ideal D) [q.IsMaximal] [q.LiesOver p]
    [Algebra.IsUnramifiedAt R q] (hq : p.primesOver D = {q})
    (h : ∀ x : D, ∃ y : R, algebraMap R D y - x ∈ q) :
    Function.Surjective (localRingHom p q (algebraMap R D) (q.over_def p)) := by
  letI := Localization.AtPrime.algebraOfLiesOver p q
  apply localRingHom_surjective_of_primesOver_eq_singleton hq
  intro z
  obtain ⟨x,rfl⟩ := q.algebraMap_residueField_surjective z
  obtain ⟨y,hy⟩ := h x
  refine ⟨algebraMap R p.ResidueField y,?_⟩
  rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply R D q.ResidueField,
    ← sub_eq_zero,← map_sub,Ideal.algebraMap_residueField_eq_zero]
  exact hy

theorem finite_equations [Algebra R A] [IsNoetherianRing A]
    [Algebra R D] [Module.Finite R D] [IsDomain D]
    (f : A →+* D) (hf : Function.Surjective f)
    (hc : f.comp (algebraMap R A) = algebraMap R D)
    (m : Ideal A) [m.IsPrime] [Algebra.IsUnramifiedAt R m]
    (q : Ideal D) [q.IsMaximal] (hm : m = q.comap f)
    (hq : (m.under R).primesOver D = {q})
    (h : ∀ x : D, ∃ y : R, algebraMap R D y - x ∈ q) :
    (RingHom.ker f).map (algebraMap A (Localization.AtPrime m)) =
      ((RingHom.ker f).under R).map (algebraMap R (Localization.AtPrime m)) := by
  let p := m.under R
  haveI : q.LiesOver p := (hq.ge rfl).2
  let a := localRingHom m q f hm
  let s := localRingHom p m (algebraMap R A) rfl
  have ha : Function.Surjective a :=
    (RingHom.surjectiveOnStalks_of_surjective hf).localRingHom_surjective _ _ hm
  have hc' (x : R) : a (algebraMap R (Localization.AtPrime m) x) = algebraMap R (Localization.AtPrime q) x := by
    rw [IsScalarTower.algebraMap_apply R A (Localization.AtPrime m),IsScalarTower.algebraMap_apply R D
      (Localization.AtPrime q), localRingHom_to_map,← hc,RingHom.comp_apply]
  haveI : Algebra.IsUnramifiedAt R q :=
    Algebra.FormallyUnramified.of_surjective (R := R)
      (show Localization.AtPrime m →ₐ[R] Localization.AtPrime q from {a with commutes' := hc'}) ha
  have hs : ∀ r, s (algebraMap R (Localization.AtPrime p) r) = algebraMap R (Localization.AtPrime m) r := by
    intro r
    rw [localRingHom_to_map, ← IsScalarTower.algebraMap_apply]
  have e : a.comp s = localRingHom p q (algebraMap R D) (q.over_def p) := by
    apply IsLocalization.ringHom_ext p.primeCompl
    ext x
    simp only [RingHom.comp_apply,hs,hc',localRingHom_to_map,
      ← IsScalarTower.algebraMap_apply]
  have he := kernel_generated (R := R) p.primeCompl s hs a
    (e.symm ▸ unique_fibre_surjective p q hq h)
  have he' : (RingHom.ker a).under A = RingHom.ker f := by
    ext x
    change a (algebraMap A (Localization.AtPrime m) x) = 0 ↔ f x = 0
    rw [localRingHom_to_map]
    exact map_eq_zero_iff _ (IsLocalization.injective _ q.primeCompl_le_nonZeroDivisors)
  rw [← he',IsLocalization.map_under m.primeCompl,Ideal.under_under]
  exact he

variable {k : Type} [Field k] [Algebra k R] [Algebra k A]

theorem Distinguished.equations [IsNoetherianRing A]
    {I m : Ideal A} [I.IsPrime] [m.IsMaximal] (hi : I ≤ m)
    {f : R →ₐ[k] A} (h : Distinguished I m f)
    (he : ((algebraMap A (Localization.AtPrime m)).comp f.toRingHom).FormallyEtale) :
    I.map (algebraMap A (Localization.AtPrime m)) =
      (I.comap f).map ((algebraMap A (Localization.AtPrime m)).comp f.toRingHom) := by
  letI := f.toRingHom.toAlgebra
  haveI : Algebra.IsEtaleAt R m := by
    apply RingHom.formallyEtale_algebraMap.mp
    rw [IsScalarTower.algebraMap_eq R A (Localization.AtPrime m)]
    exact he
  haveI : Module.Finite R (A ⧸ I) := h.finite
  let π := Ideal.Quotient.mk I
  let q := m.map π
  have hm : m = q.comap π := by
    ext x
    exact (Ideal.mem_quotient_iff_mem hi).symm
  haveI : q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hi)
  haveI : q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap'
    π (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective) q
    (hm ▸ ‹m.IsMaximal›)
  have hq : (m.under R).primesOver (A ⧸ I) = {q} := by
    ext J
    constructor
    · rintro ⟨hJ,hp⟩
      apply Ideal.comap_injective_of_surjective π Ideal.Quotient.mk_surjective
      rw [← hm]
      apply h.single _ (Ideal.IsPrime.comap π)
      · exact (Ideal.mk_ker (I := I)).ge.trans (Ideal.ker_le_comap π)
      · exact hp.over.symm
    · rintro (rfl : J = q)
      exact ⟨inferInstance,⟨congrArg (Ideal.comap f) hm⟩⟩
  have hres : ∀ x : A ⧸ I, ∃ y : R, algebraMap R (A ⧸ I) y - x ∈ q := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,hy⟩ := h.residue (Ideal.Quotient.mk m a)
    refine ⟨y,?_⟩
    change π (f y) - π a ∈ q
    rw [← map_sub]
    exact (Ideal.mem_quotient_iff_mem hi).mpr (Ideal.Quotient.eq.mp hy)
  have H := finite_equations π Ideal.Quotient.mk_surjective
    (show π.comp (algebraMap R A) = algebraMap R (A ⧸ I) from rfl) m q hm hq hres
  rw [Ideal.mk_ker] at H
  exact H

end
end ConjectureE.Projection
