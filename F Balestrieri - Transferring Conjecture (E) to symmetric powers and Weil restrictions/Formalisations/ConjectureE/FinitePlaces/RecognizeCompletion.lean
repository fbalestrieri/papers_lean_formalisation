import ConjectureE.FinitePlaces.CompletionRestriction
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-! # Recognizing completions in finite extensions

A finite extension of kᵥ containing K compatibly with k admits
a K-linear embedding of some Kᵥ' over kᵥ. A continuous homomorphism
between two completions fixing K forces the places to agree.
-/

open NumberField IsDedekindDomain
namespace ConjectureE.FinitePlaces
noncomputable section

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] (v : FinitePlace k)

theorem exists_completion {E : Type} [Field E] [Algebra (Completion v) E]
    [Module.Finite (Completion v) E] (φ : K →+* E)
    (hφ : ∀ x : k, φ (algebraMap k K x) =
      algebraMap (Completion v) E (algebraMap k (Completion v) x)) :
    ∃ (w : FinitePlace K) (h : Over w v),
      letI := overAlgebra h
      ∃ f : Completion w →ₐ[Completion v] E, ∀ x : K, f (algebraMap K (Completion w) x) = φ x := by
  letI := nontriviallyNormed v
  letI := spectralNorm.normedField (Completion v) E
  letI := spectralNorm.normedAlgebra (Completion v) E
  letI : CompleteSpace E := spectralNorm.completeSpace (Completion v) E
  letI : IsUltrametricDist E := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := Completion v) (L := E))
  have hnorm (x : k) : place φ (algebraMap k K x) = v.val x := by
    change ‖φ (algebraMap k K x)‖ = _
    rw [hφ, norm_algebraMap', norm_map]
  have nt : (place φ).IsNontrivial := by
    obtain ⟨x,hx,hx'⟩ := finite_nontrivial v
    exact ⟨algebraMap k K x, map_ne_zero_iff _ (algebraMap k K).injective |>.mpr hx,
      (hnorm x).trans_ne hx'⟩
  let w := FinitePlace.mk (inducedPrime (place φ) (nonarchimedean φ) nt)
  have he : w.val.IsEquiv (place φ) := (induced_equiv _ _ nt).symm
  have hw : Over w v := by
    apply AbsoluteValue.isEquiv_iff_lt_one_iff.mpr
    intro x
    change v.val x < 1 ↔ ‖algebraMap k (Completion w) x‖ < 1
    rw [IsScalarTower.algebraMap_apply k K, norm_map, ← hnorm]
    exact (AbsoluteValue.isEquiv_iff_lt_one_iff.mp he _).symm
  letI := overAlgebra hw
  letI := overContinuous hw
  letI := completionScalars hw
  let ψ := extend φ w he
  have hψ : Continuous ψ := continuous_extend φ w he
  have e : (fun y => ψ (algebraMap (Completion v) (Completion w) y)) =
      algebraMap (Completion v) E := by
    apply (v.maximalIdeal.denseRange_algebraMap k).equalizer
      (hψ.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _)
    funext x
    change ψ (algebraMap (Completion v) (Completion w) (algebraMap k (Completion v) x)) = _
    rw [← IsScalarTower.algebraMap_apply k (Completion v) (Completion w),
      IsScalarTower.algebraMap_apply k K (Completion w)]
    exact (extend_map _ _ he _).trans (hφ x)
  exact ⟨w, hw, ⟨ψ, congrFun e⟩, extend_map φ w he⟩

omit [Algebra k K] in
theorem unique_completion {w u : FinitePlace K} (f : Completion w →+* Completion u)
    (hf : Continuous f)
    (h : ∀ x : K, f (algebraMap K (Completion w) x) = algebraMap K (Completion u) x) :
    w = u := by
  apply FinitePlace.maximalIdeal_injective
  apply HeightOneSpectrum.ext
  apply Ideal.IsMaximal.eq_of_le (inferInstance : w.maximalIdeal.asIdeal.IsMaximal)
    u.maximalIdeal.isPrime.ne_top
  intro x hx
  let y := algebraMap (𝓞 K) K x
  have ht : ‖algebraMap K (Completion w) y‖ < 1 :=
    (FinitePlace.norm_lt_one_iff_mem K w.maximalIdeal x).mpr hx
  have hu := (hf.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht)
  apply (FinitePlace.norm_lt_one_iff_mem K u.maximalIdeal x).mp
  change ‖algebraMap K (Completion u) y‖ < 1
  apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
  simpa only [Function.comp_def, map_zero, map_pow, h] using hu

end
end ConjectureE.FinitePlaces
