import ConjectureE.GeometricCohomology.Restriction.BoxInduction

/-! # Gluing local solutions of the additive Cousin problem -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Cartan
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter Metric Complex
variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s t u : Set M} {x : M} {n m : ℕ}

namespace Cousin
variable {ι : Type} {A : Arcs M} {U : ι → Set M} {c : ι → ι → M → ℂ}
  {f g : ι → M → ℂ} {D E : Set M}

structure Solution (A : Arcs M) (U : ι → Set M) (c : ι → ι → M → ℂ)
    (D : Set M) (f : ι → M → ℂ) : Prop where
  opened : IsOpen D
  covered : D ⊆ ⋃ i, U i
  hol : ∀ i, Hol A (f i) (D ∩ U i)
  value : ∀ i j x, x ∈ D → x ∈ U i → x ∈ U j → c i j x = f i x - f j x

def Solvable (A : Arcs M) (U : ι → Set M) (c : ι → ι → M → ℂ) (K : Set M) : Prop :=
  ∃ D f, K ⊆ D ∧ Solution A U c D f

theorem difference (ho : ∀ i, IsOpen (U i)) (hf : Solution A U c D f) (hg : Solution A U c E g) :
    ∃ h : M → ℂ, Hol A h (D ∩ E) ∧ ∀ x ∈ D ∩ E, ∀ i, x ∈ U i → h x = f i x - g i x := by
  classical
  have H (x) : ∃ z, x ∈ D ∩ E → ∀ i, x ∈ U i → z = f i x - g i x := by
    by_cases hx : x ∈ D ∩ E
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hf.covered hx.1)
      refine ⟨f j x - g j x,fun _ i hi => ?_⟩
      linear_combination hf.value i j x hx.1 hi hj - hg.value i j x hx.2 hi hj
    exact ⟨0,fun h => (hx h).elim⟩
  choose h he using H
  refine ⟨h,?_,he⟩
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hf.covered hx.1)
  apply ((hf.hol i x ⟨hx.1,hi⟩).sub (hg.hol i x ⟨hx.2,hi⟩)).congr
  filter_upwards [(hf.opened.inter hg.opened).mem_nhds hx,(ho i).mem_nhds hi] with y hy hy'
  exact (he y hy i hy').symm

theorem glue (ho : ∀ i, IsOpen (U i)) {l r : M → ℂ} (hf : Solution A U c D f) (hg : Solution A U c E g)
    (hl : Hol A l D) (hr : Hol A r E)
    (he : ∀ x ∈ D ∩ E, ∀ i, x ∈ U i → l x - r x = f i x - g i x) :
    ∃ h, Solution A U c (D ∪ E) h := by
  classical
  let h (i : ι) (x : M) := if x ∈ D then f i x - l x else g i x - r x
  have h₁ (x) (hx : x ∈ D) (i : ι) : h i x = f i x - l x := if_pos hx
  have h₂ (x) (hx : x ∈ E) (i : ι) (hi : x ∈ U i) : h i x = g i x - r x := by
    by_cases hy : x ∈ D
    · rw [h₁ x hy]
      linear_combination -(he _ ⟨hy,hx⟩ i hi)
    exact if_neg hy
  refine ⟨h,hf.opened.union hg.opened,Set.union_subset hf.covered hg.covered,?_,?_⟩
  · intro i x hx
    rcases hx.1 with hD | hE
    · exact ((hf.hol i x ⟨hD,hx.2⟩).sub (hl x hD)).congr
        ((hf.opened.eventually_mem hD).mono fun y hy => (h₁ _ hy i).symm)
    apply ((hg.hol i x ⟨hE,hx.2⟩).sub (hr x hE)).congr
    filter_upwards [hg.opened.mem_nhds hE,(ho i).mem_nhds hx.2] with y hy hy'
    exact (h₂ y hy i hy').symm
  intro i j x hx hi hj
  rcases hx with hD | hE
  · rw [h₁ _ hD,h₁ _ hD,sub_sub_sub_cancel_right,hf.value i j x hD hi hj]
  rw [h₂ _ hE i hi,h₂ _ hE j hj,sub_sub_sub_cancel_right,hg.value i j x hE hi hj]

theorem Solution.restrict (hf : Solution A U c D f) (he : IsOpen E) :
    Solution A U c (D ∩ E) f :=
  ⟨hf.opened.inter he,Set.inter_subset_left.trans hf.covered,
    fun i => (hf.hol i).mono fun _ h => ⟨h.1.1,h.2⟩,
    fun i j x hx => hf.value i j x hx.1⟩

theorem solved_small (ho : ∀ i, IsOpen (U i)) (hh : ∀ i j, Hol A (c i j) (U i ∩ U j))
    (hc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → c i j x + c j k x = c i k x)
    (hi : D ⊆ ⋃ i, U i) (hd : D.Subsingleton) : Solvable A U c D := by
  rcases D.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · subst D
    exact ⟨∅,0,Set.Subset.rfl,isOpen_empty,Set.empty_subset _,
      fun i y hy => (Set.notMem_empty _ hy.1).elim,
      fun i j y hy => (Set.notMem_empty _ hy).elim⟩
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (hi hx)
  refine ⟨U k,fun i => c i k,fun y hy => (hd hy hx) ▸ hk,ho k,Set.subset_iUnion _ _,
    fun i => (hh i k).mono (by rw [Set.inter_comm]),fun i j x hx hi hj => ?_⟩
  exact eq_sub_of_add_eq (hc i j k x hi hj hx)

end Cousin

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
