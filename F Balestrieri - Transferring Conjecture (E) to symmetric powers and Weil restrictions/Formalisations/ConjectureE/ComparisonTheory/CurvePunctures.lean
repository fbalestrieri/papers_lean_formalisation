import ConjectureE.ComparisonTheory.CurveSlits

/-! # Higher cohomology on finite puncture complements -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision Lefschetz
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

variable {K : Type} [CommRing K] {n : ℕ} {X Y Z : TopCat.{0}}
    {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

variable {D S P : Set ℂ} {f : E → ℂ}

theorem gap (hp : P.Finite) {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    ∃ (l : ℂ →L[ℝ] ℝ) (a b : ℝ), a < b ∧
      (∀ z ∈ P, l z ≤ a ∨ b ≤ l z) ∧ (∃ z ∈ P, l z ≤ a) ∧ ∃ z ∈ P, b ≤ l z := by
  obtain ⟨l,h⟩ : ∃ l : ℂ →L[ℝ] ℝ, (l '' P).Nontrivial := by
    rcases (not_and_or.mp (mt Complex.ext_iff.mpr hne)) with h|h
    · exact ⟨Complex.reCLM,_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,h⟩
    exact ⟨Complex.imCLM,_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,h⟩
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,hlt⟩ := h.exists_lt
  obtain ⟨t,ht,ht'⟩ := (Set.Ioo_infinite hlt).exists_notMem_finite (hp.image l)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    ((hp.image l).isClosed.isOpen_compl.mem_nhds ht')
  have hh (z : ℂ) (hz : z ∈ P) : l z ≤ t - ε ∨ t + ε ≤ l z := by
    by_contra! h
    have H : l z ∈ Metric.ball t ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_sub_lt_iff]
      constructor <;> linarith
    exact he H ⟨z,hz,rfl⟩
  exact ⟨l,t-ε,t+ε,by linarith,hh,
    ⟨u,hu,(hh u hu).resolve_right (by have := ht.1; linarith)⟩,
    ⟨v,hv,(hh v hv).resolve_left (by have := ht.2; linarith)⟩⟩

theorem finite_punctures (hf : Continuous f) (h : ConvexSheets f K S)
    {P D : Set ℂ} (hp : P.Finite) (ho : IsOpen D) (hc : Convex ℝ D) (hd : D \ P ⊆ S) :
    TrivialAbove f K 2 (D \ P) := by
  by_cases H : P.Subsingleton
  · rcases P.eq_empty_or_nonempty with hP|⟨x,hx⟩
    · rw [hP,Set.diff_empty] at hd ⊢
      exact h D hc hd 1
    rw [H.eq_singleton_of_mem hx] at hd ⊢
    exact one_puncture hf h x ho hc hd
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.not_subsingleton_iff.mp H
  obtain ⟨l,a,b,hab,hgap,⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ := gap hp hx hy hxy
  let L := {z | l z < b}
  let R := {z | a < l z}
  let A := D ∩ L
  let B := D ∩ R
  let U := A \ (P ∩ L)
  let V := B \ (P ∩ R)
  have he : U = (D \ P) ∩ L := by ext; simp [U,A]; tauto
  have he' : V = (D \ P) ∩ R := by ext; simp [V,B]; tauto
  have hL : IsOpen L := isOpen_lt l.continuous continuous_const
  have hR : IsOpen R := isOpen_lt continuous_const l.continuous
  have cL := convex_halfSpace_lt l.toLinearMap.isLinear b
  have cR := convex_halfSpace_gt l.toLinearMap.isLinear a
  have hW : A ∩ R ⊆ D \ P := by
    intro z hz
    exact ⟨hz.1.1,fun e => (hgap z e).elim (not_le_of_gt hz.2) (not_le_of_gt hz.1.2)⟩
  have ho' := ho.sdiff hp.isClosed
  have q : Cover (D \ P) U V (A ∩ R) := by
    rw [he,he']
    refine ⟨ho'.inter hL,ho'.inter hR,fun z => ?_,fun z => ?_⟩
    · have h' : z ∈ L ∨ z ∈ R := (lt_or_ge (l z) b).imp_right (hab.trans_le ·)
      exact ⟨fun hz => h'.imp (fun e => ⟨hz,e⟩) (fun e => ⟨hz,e⟩),
        fun e => e.elim And.left And.left⟩
    exact ⟨fun hz => ⟨⟨hW hz,hz.1.2⟩,hW hz,hz.2⟩,
      fun hz => ⟨⟨hz.1.1.1,hz.1.2⟩,hz.2.2⟩⟩
  refine merge hf q ?_ ?_ (h _ ((hc.inter cL).inter cR) (hW.trans hd) 0)
  · exact finite_punctures hf h (hp.inter_of_left L) (ho.inter hL) (hc.inter cL) (q.i.trans hd)
  exact finite_punctures hf h (hp.inter_of_left R) (ho.inter hR) (hc.inter cR) (q.f.trans hd)
termination_by P.ncard
decreasing_by
  · exact Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun H => not_lt_of_ge hv' (H hv).2⟩ hp
  · exact Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun H => not_lt_of_ge hu' (H hu).2⟩ hp

theorem covering_two {g : E → B} {i : B → ℂ} (hg : IsCoveringMap g)
    (hi : IsEmbedding i) (hs : (Set.range i)ᶜ.Finite)
    (K : Type) [CommRing K] : Subsingleton (Singular (TopCat.of E) K 2) := by
  let f := i ∘ g
  have H := finite_punctures (hi.continuous.comp hg.continuous) (of_covering hg hi K) hs
    isOpen_univ convex_univ (by simp)
  have he : f ⁻¹' (Set.univ \ (Set.range i)ᶜ) = Set.univ :=
    Set.eq_univ_of_forall (fun x => ⟨trivial,fun h => h ⟨g x,rfl⟩⟩)
  unfold TrivialAbove at H
  rw [he] at H
  let e : TopCat.of E ≅ space Set.univ := TopCat.isoOfHomeo (Homeomorph.Set.univ E).symm
  haveI := H
  refine Function.LeftInverse.injective (f := restrict e.inv K 2) (g := restrict e.hom K 2)
    (fun z => ?_) |>.subsingleton
  rw [← restrict_comp,e.hom_inv_id,restrict_id]

end
end ConjectureE.ComparisonTheory.Curve
