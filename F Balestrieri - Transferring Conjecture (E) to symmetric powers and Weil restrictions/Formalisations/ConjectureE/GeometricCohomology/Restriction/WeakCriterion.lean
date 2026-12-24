import ConjectureE.GeometricCohomology.Restriction.RelativeContractions

/-! # Compact closed pairs and the weak Lefschetz criterion -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Weak
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

variable {A B D : Set X}

open Support
variable {P Q R : Set X}

theorem local_relative (l : LocallyContractibleSpace X) (p : LocallyContractibleSpace P)
    (K : Type) [CommRing K] (n : ℕ) : Weak.Local (fun _ => P) 0 K n P := by
  intro m _ z hz U hU hu
  obtain ⟨V,hv,hzv⟩ := shrink_at l hU hu
  let f := Support.sub P
  let y : space P := ⟨z,hz⟩
  haveI : Nonempty V := ⟨⟨z,hzv⟩⟩
  obtain ⟨W,hw,hyw⟩ := shrink_at (X := space P) p (hv.inner.preimage f.hom.continuous)
    (show y ∈ f ⁻¹' V from hzv)
  haveI : Nonempty W := ⟨⟨y,hyw⟩⟩
  obtain ⟨D,hD,hd⟩ := (emb P).isInducing.isOpen_iff.mp hw.inner
  have he : z ∈ D := (show y ∈ Support.sub P ⁻¹' D from hd.symm ▸ hyw)
  refine ⟨V ∩ D,1,hv.inner.inter hD,Set.singleton_subset_iff.mpr ⟨hzv,he⟩,zero_lt_one,?_⟩
  intro _ _ _ x hx hp
  cases m with
  | zero =>
    exact ExactOn.of_zero ((hv.vanish hx hp hzv hz).mono Set.inter_subset_left)
  | succ m =>
    obtain ⟨u,h⟩ := hv.positive hx
    have hu := (hp.mono hv.le).replace h
    have hc : ZeroOn (deriv (cut f K m u)) (f ⁻¹' V) := by
      rw [← cut_deriv]
      exact hu
    obtain ⟨w,h₁,h₂⟩ := hw.lift (emb P).injective hc
    refine ExactOn.succ.mpr ⟨u-w,?_,?_⟩
    · unfold RelativeOn
      rw [map_sub]
      exact h₂.mono ((Set.preimage_mono Set.inter_subset_right).trans hd.subset)
    rw [deriv_sub,h₁,sub_zero]
    exact h.mono Set.inter_subset_left

/-- A local condition on an exhaustion. Each point has arbitrarily
small contractible chart domains on which all nearby upper slices
are path connected and have trivial first cohomology. -/
def UpperSlices (A : Set X) (F : X → ℝ) (K : Type) [CommRing K] : Prop :=
  ∀ z ∈ A, ∀ U, IsOpen U → z ∈ U →
    ∃ (Y : TopCat.{0}) (_ : ContractibleSpace Y) (f : Y ⟶ X),
      Topology.IsOpenEmbedding f ∧ z ∈ Set.range f ∧ Set.range f ⊆ A ∩ U ∧
        ∃ s > F z, ∀ t, F z ≤ t → t < s → GoodPair {y | t < F (f y)} K

theorem UpperSlices.local {F : X → ℝ} (h : UpperSlices A F K) (hn : n ≤ 2) (r : ℝ) :
    Weak.Local (fun t => (lower A F t)ᶜ) r K n (level A F r) := by
  intro m hm z hz U hU hu
  obtain ⟨Y,_,f,hf,hz',hi,s,hs,he⟩ := h z hz.1 U hU hu
  have ht (t : ℝ) : f ⁻¹' (lower A F t)ᶜ = {y | t < F (f y)} := by
    ext y
    change ¬ (f y ∈ A ∧ F (f y) ≤ t) ↔ _
    simp only [(hi (Set.mem_range_self y)).1,true_and,not_le,Set.mem_setOf]
  rw [← hz.2]
  exact (uniform_chart hf hs (L := fun t => (lower A F t)ᶜ)
    (fun t a b => by rw [ht]; exact he t a b) (hm.trans hn)
      (hi.trans Set.inter_subset_right)).mono (Set.singleton_subset_iff.mpr hz')

theorem lefschetz [CompactSpace X] [T2Space X] {F : X → ℝ}
    (l : LocallyContractibleSpace X) (p : LocallyContractibleSpace P)
    (h : Exhaustion Pᶜ F) (s : UpperSlices Pᶜ F K) :
    Function.Surjective (restrict (Support.sub P) K 0) ∧
    Function.Bijective (restrict (Support.sub P) K 1) ∧
    Function.Injective (restrict (Support.sub P) K 2) := by
  have hc : IsClosed P := isOpen_compl_iff.mp h.opened
  have h₁ := relative_vanish hc (local_relative l p K 1)
    (h.vanish (s.local (n := 1) (by decide)))
  have h₂ := relative_vanish hc (local_relative l p K 2)
    (h.vanish (s.local (n := 2) (by decide)))
  exact ⟨restrict_surjective (emb _).injective h₁,
    ⟨restrict_injective (emb _).injective h₁,restrict_surjective (emb _).injective h₂⟩,
    restrict_injective (emb _).injective h₂⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
