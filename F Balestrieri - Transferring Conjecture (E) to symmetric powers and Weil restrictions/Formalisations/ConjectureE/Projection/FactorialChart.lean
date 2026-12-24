import ConjectureE.Projection.HeightOneEquations
import Mathlib.RingTheory.Unramified.LocalStructure

/-! # Local factoriality of varieties étale over affine space -/

open IsLocalRing
namespace ConjectureE.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {R A : Type} [CommRing R] [CommRing A]

theorem quasi_finite_dimension (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.QuasiFinite R A] : ringKrullDim A ≤ ringKrullDim R := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
  intro P Q h
  refine lt_of_le_of_ne (Ideal.comap_mono (show P.asIdeal ≤ Q.asIdeal from h.le)) ?_
  intro e
  apply h.ne
  exact PrimeSpectrum.ext (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) P.asIdeal Q.asIdeal
    h.le (congrArg PrimeSpectrum.asIdeal e))

variable [IsDomain A]

theorem quotient_dimension {d : ℕ} (h : ringKrullDim A ≤ d)
    (I : Ideal A) [I.IsPrime] (hn : I ≠ ⊥) :
    ∃ n : ℕ, d = n+1 ∧ ringKrullDim (A ⧸ I) ≤ n := by
  obtain ⟨x,hx,hx0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hn)
  have he : x ≠ 0 := hx0
  have H := (ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_of_ne_zero he)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans h
  cases d with
  | zero =>
    have ht := (add_le_add_left (ringKrullDim_nonneg_of_nontrivial (R := A ⧸ I)) 1).trans H
    simp at ht
    exact (not_le_of_gt zero_lt_one ht).elim
  | succ n =>
    refine ⟨n,rfl,?_⟩
    rw [Nat.cast_succ] at H
    generalize ringKrullDim (A ⧸ I) = b at *
    cases b with
    | bot => exact bot_le
    | coe x =>
      rw [← WithBot.coe_natCast,← WithBot.coe_one,← WithBot.coe_add,← WithBot.coe_add,
        WithBot.coe_le_coe,ENat.add_le_add_iff_right (by simp)] at H
      exact WithBot.coe_le_coe.mpr H

variable {k : Type} [Field k] [CharZero k] {d : ℕ}

theorem factorial_closed [Algebra k A] [Algebra.FiniteType k A]
    (v : Fin d → A) (hv : (MvPolynomial.aeval (R := k) v).toRingHom.Etale)
    (hd : ringKrullDim A ≤ d) (m : Ideal A) [m.IsMaximal] :
    UniqueFactorizationMonoid (Localization.AtPrime m) := by
  haveI := Algebra.FiniteType.isNoetherianRing k A
  apply factorial_of_principal
  intro P hP hn hp
  have hi : P.under A ≤ m :=
    (Ideal.comap_mono (le_maximalIdeal hP.ne_top)).trans
      Localization.AtPrime.under_maximalIdeal.le
  obtain ⟨n,rfl,H⟩ := quotient_dimension hd (P.under A)
    (nonzero_under_localization m.primeCompl hn)
  obtain ⟨f,h,he⟩ := pointed_projection v hv (P.under A) m hi H
  exact h.principal P hp he

theorem factorial_etale (f : MvPolynomial (Fin d) k →+* A) (hf : f.Etale)
    (P : Ideal A) [P.IsPrime] : UniqueFactorizationMonoid (Localization.AtPrime P) := by
  let R := MvPolynomial (Fin d) k
  letI := f.toAlgebra
  haveI : Algebra.Etale R A := hf
  letI := Algebra.compHom A (algebraMap k R)
  haveI : IsScalarTower k R A := .of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType k A := Algebra.FiniteType.trans (R := k) (S := R)
    inferInstance inferInstance
  have H := quasi_finite_dimension R A
  unfold R at H
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_fin] at H
  let g : MvPolynomial (Fin d) k →ₐ[k] A := IsScalarTower.toAlgHom k R A
  have hg : g.toRingHom.Etale := hf
  rw [MvPolynomial.aeval_unique g] at hg
  obtain ⟨m,hm,hl⟩ := Ideal.exists_le_maximal P (Ideal.IsPrime.ne_top inferInstance)
  haveI := factorial_closed _ hg H m
  have h : m.primeCompl ≤ P.primeCompl := fun _ h h' => h (hl h')
  let B := Localization.AtPrime m
  let L := Localization.AtPrime P
  letI := IsLocalization.localizationAlgebraOfSubmonoidLe B L _ _ h
  haveI := IsLocalization.localization_isScalarTower_of_submonoid_le B L _ _ h
  haveI := IsLocalization.isLocalization_of_submonoid_le B L _ _ h
  exact factorial_localization (A := L) (P.primeCompl.map (algebraMap A B))

end
end ConjectureE.Projection
