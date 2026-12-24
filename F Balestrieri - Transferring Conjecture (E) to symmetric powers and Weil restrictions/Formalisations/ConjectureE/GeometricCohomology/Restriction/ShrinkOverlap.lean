import Mathlib.Topology.Separation.Regular

/-! # Shrinking an overlap and induction over compact pieces -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology
variable {E : Type} [TopologicalSpace E] [T2Space E] {S T U V W : Set E}

/-- Shrink two neighborhoods of compact sets so that their overlap fits in
any prescribed neighborhood of the compact intersection. -/
theorem shrink_overlap (hS : IsCompact S) (hT : IsCompact T)
    (hU : IsOpen U) (hV : IsOpen V) (hs : S ⊆ U) (ht : T ⊆ V)
    (hW : IsOpen W) (hw : S ∩ T ⊆ W) :
    ∃ A B, IsOpen A ∧ IsOpen B ∧ S ⊆ A ∧ T ⊆ B ∧ A ⊆ U ∧ B ⊆ V ∧ A ∩ B ⊆ W := by
  have hd : Disjoint (S \ W) (T \ W) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2 (hw ⟨hx.1,hy.1⟩)
  obtain ⟨C,D,hC,hD,hc,hd,h⟩ := SeparatedNhds.of_isCompact_isCompact
    (hS.diff hW) (hT.diff hW) hd
  refine ⟨U ∩ (C ∪ W),V ∩ (D ∪ W),hU.inter (hC.union hW),hV.inter (hD.union hW),
    ?_,?_,Set.inter_subset_left,Set.inter_subset_left,?_⟩
  · intro x hx
    exact ⟨hs hx,or_iff_not_imp_right.mpr fun e => hc ⟨hx,e⟩⟩
  · intro x hx
    exact ⟨ht hx,or_iff_not_imp_right.mpr fun e => hd ⟨hx,e⟩⟩
  rintro x ⟨⟨_,hx⟩,⟨_,hy⟩⟩
  by_contra he
  exact Set.disjoint_left.mp h (hx.resolve_right he) (hy.resolve_right he)

omit [T2Space E] in
theorem compact_pieces [LocallyCompactSpace E] (hS : IsCompact S) {P : Set E → Prop}
    (empty : P ∅) (mono : ∀ {A B}, A ⊆ B → P B → P A)
    (union : ∀ {A B}, IsCompact A → IsCompact B → P A → P B → P (A ∪ B))
    (near : ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ P U) : P S := by
  have h : ∃ T, S ⊆ T ∧ IsCompact T ∧ P T := by
    refine hS.induction_on (p := fun s => ∃ T, s ⊆ T ∧ IsCompact T ∧ P T)
      ⟨∅,Set.Subset.rfl,isCompact_empty,empty⟩ ?_ ?_ ?_
    · rintro A B h ⟨T,ht,hT,hp⟩
      exact ⟨T,h.trans ht,hT,hp⟩
    · rintro A B ⟨T,ht,hT,hp⟩ ⟨U,hu,hU,hq⟩
      exact ⟨T ∪ U,Set.union_subset_union ht hu,hT.union hU,union hT hU hp hq⟩
    intro x hx
    obtain ⟨U,hU,hu,hp⟩ := near x hx
    obtain ⟨T,hT,ht,he⟩ := exists_compact_subset hU hu
    exact ⟨interior T,nhdsWithin_le_nhds (isOpen_interior.mem_nhds ht),
      T,interior_subset,hT,mono he hp⟩
  obtain ⟨T,ht,_,hp⟩ := h
  exact mono ht hp

end
end ConjectureE.GeometricCohomology.Lefschetz
