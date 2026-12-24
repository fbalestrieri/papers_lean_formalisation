import ConjectureE.Projection.FiniteJets
import Mathlib.RingTheory.Smooth.Field

/-! # A separating coordinate with prescribed differential -/

open Polynomial
namespace ConjectureE.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

def Stationary (k : Type) [Field k] [Algebra k A] (m : Ideal A) (z : A) :=
  ∃ P : k[X], P.Separable ∧ aeval z P ∈ m ^ 2

theorem interpolate (m : Ideal A) [m.IsMaximal] (s : Set (Ideal A))
    (hf : s.Finite) (hm : ∀ M ∈ s, M.IsMaximal) (a b : A) :
    ∃ g : A, g - a ∈ m ^ 2 ∧ ∀ M ∈ s, M ≠ m → g - b ∈ M := by
  classical
  let t := hf.toFinset.erase m
  have hc : IsCoprime (m ^ 2) (∏ M ∈ t, M) := by
    apply IsCoprime.pow_left
    apply IsCoprime.prod_right
    intro M hM
    obtain ⟨hne,h⟩ := Finset.mem_erase.mp hM
    haveI := hm M (hf.mem_toFinset.mp h)
    exact Ideal.isCoprime_of_isMaximal hne.symm
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp
    (show b - a ∈ m ^ 2 ⊔ (∏ M ∈ t, M) from hc.sup_eq.symm ▸ Submodule.mem_top)
  refine ⟨a + u,by simpa using hu,fun M hM hn => ?_⟩
  have h : (∏ J ∈ t, J) ≤ M :=
    Ideal.prod_le_inf.trans (Finset.inf_le (f := id) (Finset.mem_erase.mpr
      ⟨hn,hf.mem_toFinset.mpr hM⟩))
  rw [show a + u - b = -v by linear_combination he]
  exact M.neg_mem (h hv)

variable [CharZero k]

theorem residue_section (k : Type) [Field k] [CharZero k] [Algebra k A]
    (m : Ideal A) [m.IsMaximal] [Module.Finite k (A ⧸ m)] :
    ∃ i : (A ⧸ m) →ₐ[k] (A ⧸ m ^ 2), ∀ x,
      Ideal.Quotient.factor (Ideal.pow_le_self (by decide : 2 ≠ 0)) (i x) = x := by
  let h : m ^ 2 ≤ m := Ideal.pow_le_self (by decide)
  let q := Ideal.Quotient.factorₐ k h
  have hn : IsNilpotent (RingHom.ker q) := by
    refine ⟨2,?_⟩
    change RingHom.ker (Ideal.Quotient.factor h) ^ 2 = ⊥
    rw [Ideal.Quotient.factor_ker,← Ideal.map_pow,Ideal.map_quotient_self]
  letI := Ideal.Quotient.field m
  haveI : Algebra.FormallySmooth k (A ⧸ m) := .of_perfectField
  have hs : Function.Surjective q := Ideal.Quotient.factor_surjective h
  exact ⟨_,Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k _) q hs hn⟩

/-- Lift an element of the residue field in such a way that its differential
vanishes, even when it does not come from the ground field. -/
theorem stationary_interpolation (m : Ideal A) [m.IsMaximal] [Module.Finite k (A ⧸ m)]
    (s : Set (Ideal A)) (hf : s.Finite) (hm : ∀ M ∈ s, M.IsMaximal)
    (v : A) (a : A ⧸ m) (b : A) :
    ∃ g : A, Stationary k m (g - v) ∧ Ideal.Quotient.mk m g = a ∧
      ∀ M ∈ s, M ≠ m → g - b ∈ M := by
  letI := Ideal.Quotient.field m
  obtain ⟨i,hi⟩ := residue_section k m
  let c := a - Ideal.Quotient.mk m v
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (i c)
  obtain ⟨g,hg,hb⟩ := interpolate m s hf hm (v+r) b
  have he : Ideal.Quotient.mkₐ k (m ^ 2) (g - v) = i c := by
    rw [Ideal.Quotient.mkₐ_eq_mk,← hr,Ideal.Quotient.eq,sub_sub]
    exact hg
  refine ⟨g,⟨minpoly k c, Algebra.IsSeparable.isSeparable k c,?_⟩,?_,hb⟩
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ k (m ^ 2) _ = _
    rw [← aeval_algHom_apply,he,aeval_algHom_apply,minpoly.aeval,map_zero]
  · have eq := congrArg (Ideal.Quotient.factor
      (show m ^ 2 ≤ m from Ideal.pow_le_self (by decide))) he
    rw [Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.factor_mk,hi,map_sub] at eq
    simpa [c] using eq

theorem separating (m : Ideal A) [m.IsMaximal] [Module.Finite k (A ⧸ m)]
    (s : Set (Ideal A)) (hf : s.Finite) (hm : ∀ M ∈ s, M.IsMaximal) (v : A) :
    ∃ (g : A) (P : k[X]), Stationary k m (g - v) ∧
      Function.Surjective (aeval (R := k) (Ideal.Quotient.mk m g)) ∧
      aeval g P ∈ m ∧ ∀ M ∈ s, aeval g P ∈ M → M = m := by
  letI := Ideal.Quotient.field m
  haveI : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  let B := Field.powerBasisOfFiniteOfSeparable k (A ⧸ m)
  let P := minpoly k B.gen
  obtain ⟨b,hb⟩ : ∃ b : k, eval b P ≠ 0 := by
    by_contra! h
    apply minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := k) B.gen)
    exact Polynomial.funext fun r => (h r).trans (eval_zero.symm)
  obtain ⟨g,hg,he,hs⟩ :=
    stationary_interpolation (k := k) m s hf hm v B.gen (algebraMap k A b)
  refine ⟨g,P,hg,?_,?_,?_⟩
  · rw [he]
    intro x
    obtain ⟨p,_,hp⟩ := B.exists_eq_aeval x
    exact ⟨p,hp.symm⟩
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ k m _ = _
    rw [← aeval_algHom_apply,Ideal.Quotient.mkₐ_eq_mk,he]
    exact minpoly.aeval _ _
  · intro M hM h
    by_contra hn
    haveI := hm M hM
    have eq : Ideal.Quotient.mkₐ k M g = algebraMap k (A ⧸ M) b :=
      (Ideal.Quotient.eq.mpr (hs M hM hn)).trans ((Ideal.Quotient.mkₐ k M).commutes b)
    have hz : Ideal.Quotient.mkₐ k M (aeval g P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [← aeval_algHom_apply,eq,aeval_algebraMap_apply,coe_aeval_eq_eval] at hz
    exact hb ((algebraMap k (A ⧸ M)).injective (hz.trans (map_zero _).symm))

end
end ConjectureE.Projection
