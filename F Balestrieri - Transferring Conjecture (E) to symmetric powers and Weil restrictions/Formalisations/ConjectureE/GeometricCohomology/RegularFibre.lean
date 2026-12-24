import ConjectureE.GeometricCohomology.RegularMonic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RingHom.Flat

/-! # Regular sequences in finite fibres over affine space -/

namespace ConjectureE.GeometricCohomology.Parameters
noncomputable section

open RingTheory.Sequence IsLocalRing Polynomial
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {x y : R} {u v : List R}
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {n : ℕ}

local notation "Poly" => MvPolynomial (Fin n) k
local notation "var" => MvPolynomial.X (R := k) (σ := Fin n)

/-- At a geometric point, use the translated variables as parameters. -/
theorem point_parameters [IsAlgClosed k] (p : Ideal Poly) [hp : p.IsMaximal] :
    ∃ u : List Poly, u.length = n ∧ Ideal.ofList u = p := by
  obtain ⟨t, rfl⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hp
  let u := List.ofFn fun i => var i - MvPolynomial.C (t i)
  let J := Ideal.ofList u
  refine ⟨u, by simp [u], le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    apply (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).mpr
    simp
  have he : Ideal.Quotient.mkₐ k J =
      (Algebra.ofId k (Poly ⧸ J)).comp (MvPolynomial.aeval t) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    have hm : var i - MvPolynomial.C (t i) ∈ J := Ideal.subset_span
      (show _ ∈ u from List.mem_ofFn.mpr ⟨i, rfl⟩)
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub, sub_eq_zero] at h
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact h
  intro a ha
  have hz := (MvPolynomial.mem_vanishingIdeal_singleton_iff t a).mp ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← Ideal.Quotient.mkₐ_eq_mk k J, he, AlgHom.comp_apply, hz, map_zero]

theorem finite_fibre [IsAlgClosed k] (f : Poly →ₐ[k] A) (hf : f.toRingHom.Finite)
    (p : Ideal Poly) [hp : p.IsMaximal] : Module.Finite k (A ⧸ p.map f) := by
  obtain ⟨t, ht⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hp
  let I := p.map f
  let q := Ideal.Quotient.mkₐ k I
  have e : (Algebra.ofId k (A ⧸ I)).comp (MvPolynomial.aeval t) = q.comp f := by
    refine MvPolynomial.algHom_ext fun i => ?_
    have hp' : var i - MvPolynomial.C (t i) ∈ p := by
      rw [ht, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    have he : q (f (var i - MvPolynomial.C (t i))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f hp')
    rw [map_sub, map_sub, sub_eq_zero, show MvPolynomial.C (t i) = algebraMap k Poly (t i) from rfl, f.commutes,
      q.commutes] at he
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, he]
    rfl
  apply RingHom.finite_algebraMap.mp
  apply RingHom.Finite.of_comp_finite (f := (MvPolynomial.aeval (R := k) t).toRingHom)
  change ((Algebra.ofId k (A ⧸ I)).comp (MvPolynomial.aeval t)).toRingHom.Finite
  rw [e]
  exact (RingHom.Finite.of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective).comp hf

/-- Over any finite subscheme, impose a monic equation separately
on each of the flat coordinates. -/
theorem finite_parameters (g : Poly →ₐ[k] A) (hg : g.toRingHom.Flat)
    (I : Ideal A) [Module.Finite k (A ⧸ I)] :
    ∃ v : List A, v.length = n ∧ IsWeaklyRegular A v ∧ Ideal.ofList v ≤ I := by
  let q := Ideal.Quotient.mkₐ k I
  have H (i : Fin n) : ∃ p : k[X], p.Monic ∧ aeval (q (g (var i))) p = 0 :=
    IsIntegral.of_finite k _
  choose P hP h using H
  letI := g.toRingHom.toAlgebra
  haveI : Module.Flat Poly A := hg
  refine ⟨(equations P).map g, by simp [equations], (regular_monic P hP).of_flat, ?_⟩
  apply Ideal.span_le.mpr
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp ha)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← Ideal.Quotient.mkₐ_eq_mk k I, ← aeval_algHom_apply, ← aeval_algHom_apply]
  exact h i

end
end ConjectureE.GeometricCohomology.Parameters
