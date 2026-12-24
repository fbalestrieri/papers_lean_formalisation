import ConjectureE.LocalPoints.IntegralPlane

/-! # The equation of the off-diagonal in a fibre square -/

namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] {p : ℕ}

open Filter

open Polynomial

namespace Plane
variable [Algebra ℤ[X] R] (b : PowerBasis ℤ[X] R)

variable {T : Type} [CommRing T]

theorem agree_base {f g : R →+* T} (h : f (x R) = g (x R)) :
    f.comp (base R) = g.comp (base R) := by
  refine Polynomial.ringHom_ext (fun a => ?_) h
  rw [show (C a : ℤ[X]) = (a : ℤ[X]) from map_intCast C a,map_intCast,map_intCast]

theorem relation (f : R →+* T) :
    eval (f b.gen) (b.minpolyGen.map (f.comp (base R))) = 0 := by
  have H := congrArg f b.aeval_minpolyGen
  rw [map_zero,aeval_def,eval₂_eq_eval_map] at H
  rw [← Polynomial.map_map,eval_map,eval₂_at_apply]
  exact H

variable [Nontrivial R]

/-- Divide the equation in the second coordinate by V-y. Its leading
coefficient is one, so only d-1 coefficients remain to be controlled. -/
theorem divided :
    ∃ Q : R[X], Q.Monic ∧ Q.natDegree + 1 = b.dim ∧
      b.minpolyGen.map (base R) = (X-C b.gen)*Q := by
  have hr : IsRoot (b.minpolyGen.map (base R)) b.gen := by
    rw [IsRoot.def,eval_map]
    exact b.aeval_minpolyGen
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hr
  have h := b.minpolyGen_monic.map (base R)
  have h' := (monic_X_sub_C b.gen).of_mul_monic_left (hQ ▸ h)
  refine ⟨Q,h',?_,hQ⟩
  have e := b.minpolyGen_monic.natDegree_map (base R)
  rw [hQ,(monic_X_sub_C b.gen).natDegree_mul h',natDegree_X_sub_C,
    b.natDegree_minpolyGen,add_comm] at e
  exact e

def topIndex : Fin b.dim := ⟨b.dim-1,Nat.sub_lt b.dim_pos Nat.one_pos⟩

theorem diagonal :
    ∃ t : Fin b.dim → R, t (topIndex b) = 1 ∧
      ∀ (T : Type) [CommRing T] (f g : R →+* T), f (x R) = g (x R) →
        (g b.gen - f b.gen) * (∑ i, f (t i) * g (b.basis i)) = 0 := by
  obtain ⟨Q,hQ,hd,h⟩ := divided b
  refine ⟨fun i => Q.coeff i.val,?_,?_⟩
  · dsimp only
    rw [show (topIndex b).val = Q.natDegree from
      (show b.dim-1 = Q.natDegree by omega)]
    exact hQ.coeff_natDegree
  intro T _ f g he
  have H := relation b g
  rw [← agree_base he,← Polynomial.map_map,h,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,eval_mul,eval_sub,eval_X,eval_C] at H
  have h' : (Q.map f).natDegree < b.dim := natDegree_map_le.trans_lt (by omega)
  rw [eval_eq_sum_range' h',← Fin.sum_univ_eq_sum_range] at H
  simpa only [b.coe_basis,map_pow,coeff_map] using H

abbrev fibreIdeal (R : Type) [CommRing R] [Algebra ℤ[X] R] (p : ℕ) :=
  Ideal.span {(p:R),x R^p-x R}

theorem frobenius_diagonal :
    ∃ t : Fin b.dim → R, t (topIndex b) = 1 ∧ ∀ p : ℕ, p.Prime →
      (b.gen^p - b.gen) * (∑ i, t i * (b.basis i)^p) ∈ fibreIdeal R p := by
  obtain ⟨t,ht,eq⟩ := diagonal b
  refine ⟨t,ht,?_⟩
  intro p hp
  let I := fibreIdeal R p
  let π := Ideal.Quotient.mk I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rcases subsingleton_or_nontrivial (R ⧸ I) with h | h
  · exact h.elim _ _
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr
    ((map_natCast π p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (by simp))))
  have he : π (x R) = ((frobenius (R ⧸ I) p).comp π) (x R) := by
    rw [RingHom.comp_apply,frobenius_def,← map_pow,eq_comm]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.subset_span (by simp))
  simpa only [map_mul,map_sum,map_pow,map_sub,RingHom.comp_apply,frobenius_def] using
    eq _ _ _ he

end Plane
end
end ConjectureE.LocalPoints
