import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Bounds for the space of relations on generic parameters -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

open AlgebraicIndependent Cardinal

theorem adjoin_bound {x : ι → K} (hx : AlgebraicIndependent k x) {s : Set K}
    (hs : Set.range x ⊆ IntermediateField.adjoin k s) : #ι ≤ #s := by
  have he : (matroid k K).Indep (Set.range x) :=
    matroid_indep_iff.mpr hx.to_subtype_range
  have hc : Set.range x ⊆ (matroid k K).closure s := by
    rw [matroid_closure_eq]
    intro a ha
    obtain ⟨r,hr,t,ht,h⟩ := IntermediateField.mem_adjoin_iff_div.mp (hs ha)
    apply (Subalgebra.mem_algebraicClosure _ _).mpr
    by_cases hz : t = 0
    · rw [h,hz,div_zero]
      exact isAlgebraic_zero
    apply IsAlgebraic.of_mul (mem_nonZeroDivisors_iff_ne_zero.mpr hz)
      (isAlgebraic_algebraMap (A := K) (⟨t,ht⟩ : Algebra.adjoin k s))
    change IsAlgebraic _ (t * a)
    rw [h,mul_div_cancel₀ _ hz]
    exact isAlgebraic_algebraMap (A := K) (⟨r,hr⟩ : Algebra.adjoin k s)
  rw [← mk_range_eq _ hx.injective]
  exact (he.cardinalMk_le_cRk_of_subset hc).trans
    ((Matroid.cRk_closure _ _).le.trans (Matroid.cRk_le_cardinalMk _ _))

variable [Fintype ι]

theorem relation_bound {x : ι → K} (hx : AlgebraicIndependent k x) (s : Finset K)
    (L : (ι → IntermediateField.adjoin k (s : Set K)) →ₗ[IntermediateField.adjoin k (s : Set K)] K)
    (hL : Set.range x ⊆ Set.range L) :
    finrank (IntermediateField.adjoin k (s : Set K)) (LinearMap.ker L) ≤ s.card := by
  let F := IntermediateField.adjoin k (s : Set K)
  let b := finBasis F (LinearMap.range L)
  let r := finrank F (LinearMap.range L)
  let v : Fin r → K := fun i => (b i).val
  let t := (s : Set K) ∪ Set.range v
  let E := IntermediateField.adjoin k t
  have hF : F ≤ E := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have hsub : Set.range x ⊆ E := by
    intro z hz
    let u : LinearMap.range L := ⟨z,hL hz⟩
    change u.val ∈ E
    rw [← b.sum_repr u,Submodule.coe_sum]
    apply sum_mem
    intro i _
    change ((b.repr u i : F) : K) * v i ∈ E
    exact E.mul_mem (hF (b.repr u i).property)
      (IntermediateField.subset_adjoin k t (Or.inr (Set.mem_range_self i)))
  have ht := (adjoin_bound hx (s := t) hsub).trans ((mk_union_le _ _).trans
    (add_le_add (le_refl _) (mk_range_le (f := v))))
  have hz : Fintype.card ι ≤ s.card + r := by
    simp [mk_fintype] at ht
    exact_mod_cast ht
  have e : r + finrank F (LinearMap.ker L) = Fintype.card ι := by
    rw [← Module.finrank_pi (R := F)]
    exact LinearMap.finrank_range_add_finrank_ker L
  change finrank F (LinearMap.ker L) ≤ _
  omega

end
end ConjectureE.Gabber
