import ConjectureE.ComparisonTheory.CurveSheets
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible

/-! # Covering a convex domain punctured at one point -/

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

abbrev TrivialAbove (f : E → ℂ) (K : Type) [CommRing K] (n : ℕ) (D : Set ℂ) :=
  Subsingleton (Singular (space (f ⁻¹' D)) K n)

theorem above_empty (f : E → ℂ) (K : Type) [CommRing K] (n : ℕ) :
    TrivialAbove f K n ∅ := by
  haveI : IsEmpty (space (f ⁻¹' ∅)) := ⟨fun x => x.property⟩
  exact empty_zero K n

variable {D S U V W : Set ℂ} {f : E → ℂ} (hf : Continuous f)

include hf in
theorem merge (q : Cover S U V W)
    (hu : TrivialAbove f K (n+1) U) (hv : TrivialAbove f K (n+1) V)
    (hw : TrivialAbove f K n W) : TrivialAbove f K (n+1) S :=
  glue ⟨q.left.preimage hf,q.right.preimage hf,fun x => q.union (f x),fun x => q.inter (f x)⟩
    hu hv hw

def ConvexSheets (f : E → ℂ) (K : Type) [CommRing K] (S : Set ℂ) : Prop :=
  ∀ (D : Set ℂ), Convex ℝ D → D ⊆ S → ∀ n : ℕ, TrivialAbove f K (n+1) D

theorem of_covering {g : E → B} {i : B → ℂ} (hg : IsCoveringMap g)
    (hi : IsEmbedding i) (K : Type) [CommRing K] :
    ConvexSheets (i ∘ g) K (Set.range i) := by
  intro D hD hd n
  rcases D.eq_empty_or_nonempty with h|h
  · rw [h]
    exact above_empty _ K (n+1)
  have he : i '' (i ⁻¹' D) = D := Set.image_preimage_eq_of_subset hd
  haveI : ContractibleSpace (i ⁻¹' D) :=
    ((hi.homeomorphImage _).trans (Homeomorph.setCongr he)).contractibleSpace_iff.mpr
      (hD.contractibleSpace h)
  exact sheets (hg.restrictPreimage (i ⁻¹' D)) K n

include hf in
theorem split_level (l : ℂ →L[ℝ] ℝ) (r : ℝ) (ho : IsOpen D)
    (ha : TrivialAbove f K (n+1) (D ∩ {z | l z < r}))
    (hb : TrivialAbove f K (n+1) (D ∩ {z | r < l z})) :
    TrivialAbove f K (n+1) (D ∩ {z | l z ≠ r}) := by
  refine merge hf (W := ∅) ⟨ho.inter (isOpen_lt l.continuous continuous_const),
    ho.inter (isOpen_lt continuous_const l.continuous),?_,?_⟩ ha hb (above_empty _ K n)
  · intro z
    simp only [Set.mem_inter_iff,Set.mem_setOf,ne_iff_lt_or_gt,and_or_left]
  intro z
  exact iff_of_false (fun h => h) (fun h => (lt_asymm (show l z < r from h.1.2) (show r < l z from h.2.2)))

include hf in
theorem convex_split (h : ConvexSheets f K S) (l : ℂ →L[ℝ] ℝ) (r : ℝ)
    (ho : IsOpen D) (hc : Convex ℝ D) (hd : D ∩ {z | l z ≠ r} ⊆ S) :
    TrivialAbove f K (n+1) (D ∩ {z | l z ≠ r}) :=
  split_level hf l r ho
    (h _ (hc.inter (convex_halfSpace_lt l.toLinearMap.isLinear r))
      (fun _ hz => hd ⟨hz.1,ne_of_lt hz.2⟩) n)
    (h _ (hc.inter (convex_halfSpace_gt l.toLinearMap.isLinear r))
      (fun _ hz => hd ⟨hz.1,ne_of_gt hz.2⟩) n)

include hf in
theorem one_puncture (h : ConvexSheets f K S) (a : ℂ) (ho : IsOpen D) (hc : Convex ℝ D)
    (hd : D \ {a} ⊆ S) : TrivialAbove f K 2 (D \ {a}) := by
  let l := Complex.reCLM
  let r := Complex.imCLM
  let U := D ∩ {z | l z ≠ l a}
  let V := D ∩ {z | r z ≠ r a}
  have oU : IsOpen U := ho.inter (isOpen_ne_fun l.continuous continuous_const)
  have oV : IsOpen V := ho.inter (isOpen_ne_fun r.continuous continuous_const)
  have su : U ⊆ S := fun z hz => hd ⟨hz.1,fun e => hz.2 (congrArg l (show z = a from e))⟩
  have sv : V ⊆ S := fun z hz => hd ⟨hz.1,fun e => hz.2 (congrArg r (show z = a from e))⟩
  have q : Cover (D \ {a}) U V (V ∩ {z | l z ≠ l a}) := by
    refine ⟨oU,oV,fun z => ?_,fun z => ?_⟩
    · change z ∈ D ∧ z ≠ a ↔ (z ∈ D ∧ l z ≠ l a) ∨ (z ∈ D ∧ r z ≠ r a)
      rw [← and_or_left]
      exact and_congr_right fun _ => (not_congr Complex.ext_iff).trans not_and_or
    change (z ∈ D ∧ r z ≠ r a) ∧ l z ≠ l a ↔
      (z ∈ D ∧ l z ≠ l a) ∧ z ∈ D ∧ r z ≠ r a
    tauto
  refine merge hf q (convex_split hf h l (l a) ho hc su)
    (convex_split hf h r (r a) ho hc sv) ?_
  apply split_level hf l (l a) oV
  · rw [show V ∩ {z | l z < l a} = (D ∩ {z | l z < l a}) ∩ {z | r z ≠ r a}
      from Set.inter_right_comm ..]
    exact convex_split hf h r (r a) (ho.inter (isOpen_lt l.continuous continuous_const))
      (hc.inter (convex_halfSpace_lt l.toLinearMap.isLinear _))
      (fun _ hz => sv ⟨hz.1.1,hz.2⟩)
  rw [show V ∩ {z | l a < l z} = (D ∩ {z | l a < l z}) ∩ {z | r z ≠ r a}
    from Set.inter_right_comm ..]
  exact convex_split hf h r (r a) (ho.inter (isOpen_lt continuous_const l.continuous))
    (hc.inter (convex_halfSpace_gt l.toLinearMap.isLinear _))
    (fun _ hz => sv ⟨hz.1.1,hz.2⟩)

end
end ConjectureE.ComparisonTheory.Curve
