import ConjectureE.LocalPoints.DifferentialVanishing
import Mathlib.FieldTheory.Finite.Basic

/-! # Detecting points by the Frobenius congruences -/

namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] {p : ℕ}

def Determines (x y : R) : Prop :=
  ∀ (T : Type) [CommRing T] (f g : R →+* T), f x = g x → f y = g y → f = g

theorem point_of_fixed (hp : Nat.Prime p) [CharP R p]
    (h : ∀ a : R, a^p = a) {w : R} (hw : w ≠ 0) : ∃ f : R →+* ZMod p, f w ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn : Ideal.span {1 - w^(p-1)} ≠ (⊤ : Ideal R) := by
    intro he
    apply hw
    apply (Ideal.span_singleton_eq_top.mp he).mul_right_eq_zero.mp
    rw [sub_mul,one_mul,← pow_succ,Nat.sub_add_cancel hp.one_lt.le,h,sub_self]
  obtain ⟨I,hI,hi⟩ := Ideal.exists_le_maximal _ hn
  letI := Ideal.Quotient.field I
  let π := Ideal.Quotient.mk I
  haveI : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr
    ((map_natCast π p).symm.trans (by rw [CharP.cast_eq_zero, map_zero]))
  have hπ : π w ≠ 0 := by
    intro hw'
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.span_singleton_le_iff_mem I |>.mp hi)
    have ht : p-1 ≠ 0 := by have := hp.one_lt; omega
    rw [map_sub,map_one,map_pow,hw',zero_pow ht,sub_zero] at hz
    exact one_ne_zero hz
  let j := ZMod.castHom (m := p) dvd_rfl (R ⧸ I)
  have surj : Function.Surjective j := by
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    have H := (Subfield.mem_bot_iff_pow_eq_self (R ⧸ I) p (x := π b)).mpr
      (by rw [← map_pow,h])
    rw [← ZMod.fieldRange_castHom_eq_bot p] at H
    exact H
  let e := RingEquiv.ofBijective j ⟨j.injective,surj⟩
  exact ⟨e.symm.toRingHom.comp π,fun he => hπ (e.symm.injective
    (he.trans (map_zero e.symm).symm))⟩

theorem point_of_congruences (hp : Nat.Prime p) {x y w : R} (det : Determines x y)
    (hw : w ∉ Ideal.span {y^p-y,(p:R),x^p-x}) : ∃ f : R →+* ZMod p, f w ≠ 0 := by
  let I := Ideal.span {y^p-y,(p:R),x^p-x}
  let π := Ideal.Quotient.mk I
  have ne : π w ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hw
  haveI : Nontrivial (R ⧸ I) := ⟨_,_,ne⟩
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr
    ((map_natCast π p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (by simp))))
  have e : (frobenius (R ⧸ I) p).comp π = π := by
    apply det
    · rw [RingHom.comp_apply,frobenius_def,← map_pow]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.subset_span (by simp))
    · rw [RingHom.comp_apply,frobenius_def,← map_pow]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.subset_span (by simp))
  have h (a : R ⧸ I) : a^p = a := by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun e b
  obtain ⟨f,hf⟩ := point_of_fixed hp h ne
  exact ⟨f.comp π,hf⟩

/-- A point avoiding w is forced by low-order derivative identities
on the complement of the diagonal of the fibre square. Here the two
points in a fibre have coordinates y and its Frobenius image. -/
theorem point_of_obstruction (D : Derivation ℤ R R) (hp : Nat.Prime p)
    {x y w z : R} {m : ℕ} (hm : m.factorial < p)
    (det : Determines x y) (hw : D x ∣ w)
    (jets : ∀ i < m, (y^p-y) * D^[i] z ∈ Ideal.span {(p:R),x^p-x})
    (low : w^(loss m + m) * z ∉ Ideal.span {(p:R),(x^p-x)^m}) :
    ∃ f : R →+* ZMod p, f w ≠ 0 := by
  apply point_of_congruences hp det
  intro h
  apply low
  apply order_of_weighted_jets D hp hm
  · obtain ⟨a,ha⟩ := hw
    apply Ideal.mem_span_pair.mpr
    refine ⟨a * x^(p-1) * D x,-a,?_⟩
    rw [map_sub,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,ha]
    ring
  · intro i hi
    obtain ⟨a,b,hb,he⟩ := Ideal.mem_span_insert.mp h
    rw [he,add_mul,mul_assoc]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (jets i hi)) (Ideal.mul_mem_right _ _ hb)

end
end ConjectureE.LocalPoints
