import ConjectureE.Ultra.UltraFrobenius

/-! # Fixed points of finite-field Frobenius on the plane model -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
variable {F R : Type} [Field F] [Finite F] [CommRing R]

theorem fixed_scalar {E : Type} [Field E] (g : F →+* E)
    {z : E} (h : z^(Nat.card F) = z) : z ∈ g.range := by
  letI := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at h
  have hs : ((X : F[X])^(Fintype.card F) - X).Splits := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
    exact Finset.card_univ
  apply hs.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card)
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,IsRoot.def,eval_sub,eval_pow,eval_X,h,sub_self]

theorem fixed_point (j : F →+* R) (h : ∀ a : R, a^(Nat.card F) = a)
    {w : R} (hw : w ≠ 0) : ∃ f : R →+* F, f.comp j = RingHom.id F ∧ f w ≠ 0 := by
  letI := Fintype.ofFinite F
  have hq : 1 < Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hn : Ideal.span {1 - w^(Nat.card F-1)} ≠ (⊤ : Ideal R) := by
    intro he
    apply hw
    apply (Ideal.span_singleton_eq_top.mp he).mul_right_eq_zero.mp
    rw [sub_mul,one_mul,← pow_succ,Nat.sub_add_cancel hq.le,h,sub_self]
  obtain ⟨I,hI,hi⟩ := Ideal.exists_le_maximal _ hn
  letI := Ideal.Quotient.field I
  let π := Ideal.Quotient.mk I
  have hπ : π w ≠ 0 := by
    intro hw'
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.span_singleton_le_iff_mem I |>.mp hi)
    have ht : Nat.card F-1 ≠ 0 := by omega
    rw [map_sub,map_one,map_pow,hw',zero_pow ht,sub_zero] at hz
    exact one_ne_zero hz
  have hs : Function.Surjective (π.comp j) := by
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact fixed_scalar (π.comp j) (by rw [← map_pow,h])
  let e := RingEquiv.ofBijective (π.comp j) ⟨(π.comp j).injective,hs⟩
  exact ⟨e.symm.toRingHom.comp π,RingHom.ext fun a => e.symm_apply_apply a,
    fun he => hπ (e.symm.injective (he.trans (map_zero e.symm).symm))⟩

variable [Algebra F[X] R] (b : PowerBasis F[X] R)

theorem rational_of_congruences {w : R}
    (hw : w ∉ Ideal.span {x F R - (x F R)^(Nat.card F), b.gen^(Nat.card F) - b.gen}) :
    ∃ f : R →+* F, f.comp ((base F R).comp C) = RingHom.id F ∧ f w ≠ 0 := by
  let I := Ideal.span {x F R - (x F R)^(Nat.card F), b.gen^(Nat.card F) - b.gen}
  let π := Ideal.Quotient.mk I
  have ne : π w ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hw
  have he : π.comp (qPower F R) = π := by
    have hc : (π.comp (qPower F R)).comp (base F R) = π.comp (base F R) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · change π (qPower F R (base F R (C a))) = _
        rw [qPower_C]; rfl
      · change π (qPower F R (x F R)) = π (x F R)
        rw [qPower_apply]
        exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.subset_span (by simp))).symm
    have hy : π (qPower F R b.gen) = π b.gen := by
      rw [qPower_apply]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.subset_span (by simp))
    apply RingHom.ext
    intro a
    rw [← expand b a,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_mul,show (π.comp (qPower F R)) (base F R _) = π (base F R (coef b i a))
      from DFunLike.congr_fun hc _,b.coe_basis,map_pow,map_pow,RingHom.comp_apply,hy]
  have h (z : R ⧸ I) : z^(Nat.card F) = z := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow,← qPower_apply]
    exact DFunLike.congr_fun he a
  obtain ⟨f,hf,hn⟩ := fixed_point (π.comp ((base F R).comp C)) h ne
  exact ⟨f.comp π,hf,hn⟩

end Plane
end
end ConjectureE.Ultra
