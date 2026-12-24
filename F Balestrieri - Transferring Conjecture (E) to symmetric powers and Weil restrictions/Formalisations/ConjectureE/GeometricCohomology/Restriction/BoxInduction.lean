import ConjectureE.GeometricCohomology.Restriction.RectTube

/-! # A compact box induction principle -/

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

variable {K : Set (Vec n)} {a : Axis n} {c : ℝ} {D : Set (Vec n)}

theorem chain_open [T2Space M] {K : Set M} (hK : IsCompact K)
    {C : Set (Set M)} (h : ∀ D ∈ C, D ⊆ K ∧ IsCompact D)
    (hc : IsChain (· ⊆ ·) C) (hn : C.Nonempty)
    {U : Set M} (ho : IsOpen U) (hu : ⋂₀ C ⊆ U) : ∃ D ∈ C, D ⊆ U := by
  let V (D : C) := D.valᶜ
  haveI : Nonempty C := hn.to_subtype
  have hd : Directed (· ⊆ ·) V := by
    intro A B
    by_cases he : A.val = B.val
    · exact ⟨A,Set.Subset.rfl,(Subtype.ext he : A = B) ▸ Set.Subset.rfl⟩
    rcases hc A.property B.property he with i | i
    · exact ⟨A,Set.Subset.rfl,Set.compl_subset_compl.mpr i⟩
    · exact ⟨B,Set.compl_subset_compl.mpr i,Set.Subset.rfl⟩
  have hi : K \ U ⊆ ⋃ d, V d := by
    intro x hx
    by_contra e
    exact hx.2 (hu (Set.mem_sInter.mpr fun D hD => Classical.byContradiction
      fun hm => e (Set.mem_iUnion.mpr ⟨⟨D,hD⟩,hm⟩)))
  obtain ⟨D,i⟩ := (hK.diff ho).elim_directed_cover V
    (fun d => (h _ d.property).2.isClosed.isOpen_compl) hi hd
  refine ⟨_,D.property,fun x hx => ?_⟩
  exact Classical.byContradiction fun he => i ⟨(h _ D.property).1 hx,he⟩ hx

theorem box_induction (P : Set (Vec n) → Prop) (hK : IsCompact K) (hb : Boxed K)
    (h₀ : ∀ D ⊆ K, D.Subsingleton → P D)
    (ho : ∀ D ⊆ K, P D → ∃ U, IsOpen U ∧ D ⊆ U ∧ ∀ S ⊆ U, P S)
    (hs : ∀ D ⊆ K, IsCompact D → Boxed D → ∀ (a : Axis n) (c : ℝ),
      Within (fun y => (a.get y).re) D c →
      P (D ∩ {y | (a.get y).re ≤ c}) → P (D ∩ {y | c ≤ (a.get y).re}) → P D) :
    P K := by
  by_contra h
  let S := {D : Set (Vec n) | D ⊆ K ∧ IsCompact D ∧ Boxed D ∧ ¬ P D}
  have chain : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ D ∈ S, ∀ U ∈ C, D ⊆ U := by
    intro C hc hc' hn
    have H (U) (hu : U ∈ C) : U ⊆ K ∧ IsCompact U := ⟨(hc hu).1,(hc hu).2.1⟩
    have hd : ⋂₀ C ⊆ K := (Set.sInter_subset_of_mem hn.choose_spec).trans (H _ hn.choose_spec).1
    have hc'' := hK.of_isClosed_subset (isClosed_sInter fun D hD => (H _ hD).2.isClosed) hd
    refine ⟨⋂₀ C,⟨hd,hc'',?_,?_⟩,fun _ hU => Set.sInter_subset_of_mem hU⟩
    · intro x hx
      exact Set.mem_sInter.mpr fun D hD => (hc hD).2.2.1 x
        (fun a => (hx a).mono (Set.sInter_subset_of_mem hD))
    intro hp
    obtain ⟨U,hU,i,h'⟩ := ho _ hd hp
    obtain ⟨D,hD,j⟩ := chain_open hK H hc' hn hU i
    exact (hc hD).2.2.2 (h' D j)
  obtain ⟨D,hD,hmin⟩ := zorn_superset_nonempty S chain K ⟨Set.Subset.rfl,hK,hb,h⟩
  obtain ⟨_,hc,he,hp⟩ := hmin.prop
  have hn : ¬ D.Subsingleton := fun h => hp (h₀ D hD h)
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.not_subsingleton_iff.mp hn
  obtain ⟨a,ha⟩ := Axis.separate hxy
  have H : ∃ x ∈ D, ∃ y ∈ D, (a.get x).re < (a.get y).re := by
    rcases ha.lt_or_gt with i | i
    · exact ⟨x,hx,y,hy,i⟩
    exact ⟨y,hy,x,hx,i⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := H
  obtain ⟨c,h₁,h₂⟩ := exists_between hxy
  apply hp
  refine hs D hD hc he a c ⟨x,hx,y,hy,h₁.le,h₂.le⟩ ?_ ?_
  · by_contra hf
    have hcl := isClosed_le (continuous_re.comp a.cont) (continuous_const (y := c))
    have hi : D ⊆ D ∩ {y | (a.get y).re ≤ c} :=
      hmin.2 ⟨Set.inter_subset_left.trans hD,hc.inter_right hcl,he.le a c,hf⟩ Set.inter_subset_left
    exact h₂.not_ge (hi hy).2
  by_contra hf
  have hcl := isClosed_le (continuous_const (y := c)) (continuous_re.comp a.cont)
  have hi : D ⊆ D ∩ {y | c ≤ (a.get y).re} :=
    hmin.2 ⟨Set.inter_subset_left.trans hD,hc.inter_right hcl,he.ge a c,hf⟩ Set.inter_subset_left
  exact h₁.not_ge (hi hx).2

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
