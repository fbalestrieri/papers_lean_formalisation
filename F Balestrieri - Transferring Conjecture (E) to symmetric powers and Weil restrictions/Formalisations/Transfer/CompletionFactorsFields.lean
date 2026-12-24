import Transfer.CompletionFactorsArch

/-! # The real and complex factor fields

Each archimedean tensor factor identifies with ℝ or ℂ. At a complex
place, composing with complex conjugation if necessary ensures that
the identification induces the chosen embedding of L.
-/

open ConjectureEGeometry.ZeroCycles.Localization NumberField
open scoped ComplexConjugate
namespace ConjectureE.Transfer.CompletionFactors.Arch
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

private theorem complex_surjective_of_nonreal {D : Type} [Field D] (u : D →+* ℂ)
    (hr : ∀ t : ℝ, (t : ℂ) ∈ Set.range u) (hn : ¬ComplexEmbedding.IsReal u) :
    Function.Surjective u := by
  obtain ⟨x,hx⟩ : ∃ x, (u x).im ≠ 0 := by
    by_contra! h
    exact hn (ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x => Complex.conj_eq_iff_im.mpr (h x)))
  intro z
  let s := z.im / (u x).im
  obtain ⟨a,ha⟩ := hr (z.re - s * (u x).re)
  obtain ⟨b,hb⟩ := hr s
  refine ⟨a + b*x,?_⟩
  rw [map_add,map_mul,ha,hb]
  apply Complex.ext
  · simp
  · simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_mul,
      zero_add,add_zero] using div_mul_cancel₀ z.im hx

variable {F L : Type} [Field F] [Field L] [Algebra F L] [Module.Finite F L]

attribute [local instance] Weil.rightFactor Pushdown.rightScalars

section Real
variable [Algebra F ℝ] (j : Factor F ℝ L)
local notation "D" => FactorField F ℝ L j

/-- At a real place of L the canonical inclusion of ℝ is an isomorphism. -/
theorem real_bijective (h : (above ℝ j).IsReal) :
    Function.Bijective (algebraMap ℝ (D)) := by
  refine ⟨(algebraMap ℝ (D)).injective,fun y => ?_⟩
  refine ⟨(real_embedding j h).embedding y,(embed ℝ j).injective ?_⟩
  exact ((embed ℝ j).commutes _).trans ((real_embedding j h).coe_embedding_apply _)

def realIso (h : (above ℝ j).IsReal) : D ≃ₐ[ℝ] ℝ :=
  (AlgEquiv.ofBijective (Algebra.ofId ℝ (D)) (real_bijective j h)).symm

theorem realIso_right (h : (above ℝ j).IsReal) (x : L) :
    realIso j h (algebraMap L (D) x) = InfinitePlace.embedding_of_isReal h x := by
  apply Complex.ofReal_injective
  rw [InfinitePlace.embedding_of_isReal_apply]
  have e : (above ℝ j).embedding = extend ℝ j :=
    InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.mp h)
  rw [e]
  change algebraMap ℝ ℂ _ = embed ℝ j (algebraMap L (D) x)
  rw [← (embed ℝ j).commutes]
  exact congrArg (embed ℝ j) ((realIso j h).symm_apply_apply _)

end Real

section Complex

variable (A : Type) [Field A] [Algebra F A] [Algebra A ℂ] (j : Factor F A L)
local notation "D" => FactorField F A L j

theorem complex_bijective (hr : ∀ t : ℝ, (t : ℂ) ∈ Set.range (algebraMap A ℂ))
    (h : (above A j).IsComplex) : Function.Bijective (embed A j) := by
  refine ⟨(embed A j).injective,complex_surjective_of_nonreal (embed A j).toRingHom ?_ ?_⟩
  · intro t
    obtain ⟨a,ha⟩ := hr t
    exact ⟨algebraMap A (D) a,((embed A j).commutes a).trans ha⟩
  · intro hu
    exact (InfinitePlace.isComplex_mk_iff.mp h) (hu.comp _)

theorem complex_iso_description (hr : ∀ t : ℝ, (t : ℂ) ∈ Set.range (algebraMap A ℂ))
    (h : (above A j).IsComplex) :
    ∃ e : D ≃+* ℂ, (∀ x : L, e (algebraMap L (D) x) = (above A j).embedding x) ∧
      ((∀ x : A, e (algebraMap A (D) x) = algebraMap A ℂ x) ∨
        (∀ x : A, e (algebraMap A (D) x) = conj (algebraMap A ℂ x))) := by
  let e := (AlgEquiv.ofBijective (embed A j) (complex_bijective A j hr h)).toRingEquiv
  rcases InfinitePlace.embedding_mk_eq (extend A j) with he | he
  · exact ⟨e,(fun x => (DFunLike.congr_fun he x).symm),Or.inl ((embed A j).commutes)⟩
  · exact ⟨e.trans Complex.conjAe.toRingEquiv,(fun x => (DFunLike.congr_fun he x).symm),
      Or.inr fun x => congrArg conj ((embed A j).commutes x)⟩

end Complex
end
end ConjectureE.Transfer.CompletionFactors.Arch
