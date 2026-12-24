import ConjectureE.Gabber.PowerNormalisation

/-! # Kernels of sums with an invertible summand -/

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

variable {l m : ℕ} (L : Fin (l+1) → Type)
  [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

def addMaps (f : ∀ i, L i →ₗ[R] M) : (∀ i, L i) →ₗ[R] M :=
  ∑ i, (f i).comp (LinearMap.proj i)

theorem addMaps_apply (f : ∀ i, L i →ₗ[R] M) (x : ∀ i, L i) :
    addMaps L f x = ∑ i, f i (x i) := by
  simp [addMaps]

theorem sum_kernel (f : ∀ i, L i →ₗ[R] M) (i : Fin (l+1)) (h : Function.Bijective (f i)) :
    Nonempty (LinearMap.ker (addMaps L f) ≃ₗ[R] (∀ j, L (i.succAbove j))) := by
  let v : LinearMap.ker (addMaps L f) →ₗ[R] ∀ j, L (i.succAbove j) :=
    LinearMap.pi fun j => (LinearMap.proj (i.succAbove j)).comp (LinearMap.ker (addMaps L f)).subtype
  have he (x : LinearMap.ker (addMaps L f)) :
      f i (x.val i) = -(∑ j, f (i.succAbove j) (v x j)) := by
    have e := LinearMap.mem_ker.mp x.property
    rw [addMaps_apply,Fin.sum_univ_succAbove _ i] at e
    exact eq_neg_of_add_eq_zero_left e
  refine ⟨LinearEquiv.ofBijective v ⟨?_,?_⟩⟩
  · intro x y heq
    apply Subtype.ext
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl|⟨t,rfl⟩
    · exact h.1 (by rw [he,he,heq])
    · exact congrFun heq t
  · intro y
    obtain ⟨t,ht⟩ := h.2 (-(∑ j, f (i.succAbove j) (y j)))
    refine ⟨⟨i.insertNth t y,?_⟩,?_⟩
    · rw [LinearMap.mem_ker,addMaps_apply,Fin.sum_univ_succAbove _ i]
      simp [ht]
    · funext j
      exact Fin.insertNth_apply_succAbove ..

theorem sum_projective (f : ∀ i, L i →ₗ[R] M) (i : Fin (l+1)) (h : Function.Bijective (f i))
    (hf : ∀ j, i ≠ j → Module.Finite R (L j))
    (hp : ∀ j, i ≠ j → Projective R (L j))
    (hr : ∀ j, i ≠ j → ∀ p : PrimeSpectrum R, rankAtStalk (L j) p = m) :
    Module.Finite R (LinearMap.ker (addMaps L f)) ∧ Projective R (LinearMap.ker (addMaps L f)) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk (LinearMap.ker (addMaps L f)) p = l*m := by
  haveI : ∀ j, Module.Finite R (L (i.succAbove j)) := fun j => hf _ (i.succAbove_ne j).symm
  haveI : ∀ j, Projective R (L (i.succAbove j)) := fun j => hp _ (i.succAbove_ne j).symm
  haveI : Projective R (DirectSum (Fin l) (fun j => L (i.succAbove j))) :=
    Projective.directSum_iff.mpr (fun j => hp _ (i.succAbove_ne j).symm)
  haveI := Projective.of_equiv
    (DirectSum.linearEquivFunOnFintype R (Fin l) (fun j => L (i.succAbove j)))
  obtain ⟨e⟩ := sum_kernel L f i h
  refine ⟨Module.Finite.equiv e.symm,Projective.of_equiv e.symm,fun p => ?_⟩
  rw [rankAtStalk_eq_of_equiv e,rankAtStalk_pi,finsum_eq_sum_of_fintype]
  simp [fun j => hr _ (i.succAbove_ne j).symm p]

end
end ConjectureE.Gabber
