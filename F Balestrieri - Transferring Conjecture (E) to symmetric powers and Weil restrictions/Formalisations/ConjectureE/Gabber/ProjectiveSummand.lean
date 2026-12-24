import ConjectureE.Gabber.AvoidingLinearZeros
import ConjectureE.Gabber.DualFrame
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Splitting off a free summand by choosing a section over the ground field -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

open scoped TensorProduct
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {d r m n : ℕ}

open MvPolynomial
variable [Algebra k R]

theorem Generated.choose [Infinite k] [Fintype ι] (h : Generated k R d) (A : J → ι → R)
    (hr : ∀ (L : Type) [Field L] [Algebra k L] (f : R →ₐ[k] L),
      d < finrank L (Submodule.span L (Set.range fun j => f ∘ A j))) :
    ∃ c : ι → k, Ideal.span (Set.range fun j => ∑ i, A j i * algebraMap k R (c i)) = ⊤ := by
  obtain ⟨P,hP,hE⟩ := h.avoid A hr
  by_contra! h
  apply hP
  apply MvPolynomial.funext
  intro c
  obtain ⟨p,hp,hi⟩ := Ideal.exists_le_maximal _ (h c)
  let f := IsScalarTower.toAlgHom k R p.ResidueField
  have he (j : J) : ∑ i, f (A j i) * (algebraMap k p.ResidueField) (c i) = 0 := by
    have hz : f (∑ i, A j i * algebraMap k R (c i)) = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr (hi (Ideal.subset_span (Set.mem_range_self j)))
    simpa only [map_sum,map_mul,f.commutes] using hz
  have ha := hE _ f (algebraMap k p.ResidueField ∘ c) he
  rw [map_zero]
  apply (algebraMap k p.ResidueField).injective
  rw [map_zero,← ha]
  rw [aeval_def,eval₂_comp]

theorem Generated.frame_summand [Infinite k] (h : Generated k R d)
    [Module.Finite R M] [Projective R M] (hr : ∀ p : PrimeSpectrum R, d < rankAtStalk M p)
    (v : Fin m → M) (a : Fin m → Dual R M) (e : ∀ z, ∑ i, a i z • v i = z) :
    ∃ (c : Fin m → k) (l : Dual R M), l (∑ i, algebraMap k R (c i) • v i) = 1 := by
  let A (j i : Fin m) := a j (v i)
  have he (L : Type) [Field L] [Algebra k L] (f : R →ₐ[k] L) :
      d < finrank L (Submodule.span L (Set.range fun j => f ∘ A j)) := by
    letI : Algebra R L := f.toRingHom.toAlgebra
    apply lt_of_lt_of_le _ (dual_frame_rank (K := L) v a e)
    let p : PrimeSpectrum L := ⟨⊥,inferInstance⟩
    have H := hr (PrimeSpectrum.comap (algebraMap R L) p)
    rw [← rankAtStalk_baseChange,rankAtStalk_eq_finrank_of_free] at H
    exact H
  obtain ⟨c,hc⟩ := h.choose A he
  let z := ∑ i, algebraMap k R (c i) • v i
  have H (j : Fin m) : ∑ i, A j i * algebraMap k R (c i) = a j z := by
    simp [z,A,mul_comm]
  simp_rw [H] at hc
  have hz : (1 : R) ∈ Submodule.span R (Set.range fun j => a j z) := by
    change (1 : R) ∈ Ideal.span _
    rw [hc]; trivial
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hz
  exact ⟨c,∑ i, b i • a i,by rw [LinearMap.sum_apply]; exact hb⟩

theorem Generated.summand [Infinite k] (h : Generated k R d)
    [Module.Finite R M] [Projective R M] (hr : ∀ p : PrimeSpectrum R, d < rankAtStalk M p) :
    ∃ (z : M) (l : Dual R M), l z = 1 := by
  obtain ⟨m,v,a,e⟩ := dual_frame R M
  obtain ⟨c,l,hc⟩ := h.frame_summand hr v a e
  exact ⟨_,l,hc⟩

end
end ConjectureE.Gabber
