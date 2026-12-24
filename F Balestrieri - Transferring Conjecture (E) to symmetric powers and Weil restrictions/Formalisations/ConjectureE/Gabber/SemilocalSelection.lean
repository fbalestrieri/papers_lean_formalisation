import ConjectureE.Gabber.PowerNormalisation

/-! # Semilocalising at a finite set of points of an affine scheme -/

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

namespace Selected
variable {T : Set (PrimeSpectrum R)}

/-- Denominators which are units at all the selected points. -/
def away (T : Set (PrimeSpectrum R)) : Submonoid R where
  carrier := {x | ∀ q ∈ T, x ∉ q.asIdeal}
  one_mem' := fun q _ => q.isPrime.one_notMem
  mul_mem' := fun h g q hq => q.isPrime.mul_notMem (h q hq) (g q hq)

theorem disjoint {q : PrimeSpectrum R} (hq : q ∈ T) :
    Disjoint (away T : Set R) q.asIdeal :=
  Set.disjoint_left.mpr fun _ h => h q hq

theorem contained (ht : T.Finite) {I : Ideal R} (h : Disjoint (away T : Set R) I) :
    ∃ q ∈ T, I ≤ q.asIdeal := by
  obtain ⟨p,hp⟩ : T.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn] at h
    exact Set.disjoint_left.mp h (show (0 : R) ∈ away (∅ : Set (PrimeSpectrum R)) from fun _ hx => hx.elim) I.zero_mem
  apply (Ideal.subset_union_prime_finite ht (f := PrimeSpectrum.asIdeal) p p
    (fun q _ _ _ => q.isPrime)).mp
  intro x hx
  by_contra hn
  exact Set.disjoint_left.mp h
    (show x ∈ away T from fun q hq h' => hn (Set.mem_iUnion₂.mpr ⟨q,hq,h'⟩)) hx

theorem shrink (ht : T.Finite) {U : TopologicalSpace.Opens (PrimeSpectrum R)}
    (h : T ⊆ U) : ∃ x ∈ away T, PrimeSpectrum.basicOpen x ≤ U := by
  let I := PrimeSpectrum.vanishingIdeal (U : Set (PrimeSpectrum R))ᶜ
  have he : PrimeSpectrum.zeroLocus (I : Set R) = (U : Set (PrimeSpectrum R))ᶜ :=
    (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).trans U.isOpen.isClosed_compl.closure_eq
  have hd : ¬ Disjoint (away T : Set R) I := by
    intro hd
    obtain ⟨q,hq,hI⟩ := contained ht hd
    have e : q ∈ PrimeSpectrum.zeroLocus (I : Set R) := hI
    rw [he] at e
    exact e (h hq)
  obtain ⟨x,hx,hI⟩ := Set.not_disjoint_iff.mp hd
  refine ⟨x,hx,fun q hq => ?_⟩
  by_contra hn
  have hu : q ∈ PrimeSpectrum.zeroLocus (I : Set R) := by rw [he]; exact hn
  exact hq (hu hI)

theorem semilocal (ht : T.Finite) (S : Type) [CommRing S] [Algebra R S]
    [IsLocalization (away T) S] : Finite (MaximalSpectrum S) := by
  let u := algebraMap R S
  have h (P : MaximalSpectrum S) : ∃ q ∈ T, P.asIdeal = Ideal.map u q.asIdeal := by
    have hd := ((IsLocalization.isPrime_iff_isPrime_disjoint (away T) S _).mp
      P.isMaximal.isPrime).2
    obtain ⟨q,hq,hl⟩ := contained ht hd
    have hn := (IsLocalization.map_algebraMap_ne_top_iff_disjoint (away T) S _).mpr (disjoint hq)
    refine ⟨q,hq,P.isMaximal.eq_of_le hn ?_⟩
    exact (IsLocalization.map_under (away T) S P.asIdeal).symm.le.trans (Ideal.map_mono hl)
  choose q hq he using h
  haveI := ht.to_subtype
  apply Finite.of_injective (fun P => (⟨q P,hq P⟩ : T))
  exact fun P Q e => MaximalSpectrum.ext ((he P).trans
    ((congrArg (fun r : PrimeSpectrum R => Ideal.map u r.asIdeal) (congrArg Subtype.val e)).trans
      (he Q).symm))

end Selected

end
end ConjectureE.Gabber
