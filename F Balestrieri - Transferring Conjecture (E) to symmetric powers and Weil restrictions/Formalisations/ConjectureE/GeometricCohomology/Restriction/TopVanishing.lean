import ConjectureE.GeometricCohomology.Restriction.SplitSupports
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! # Cohomological dimension of chart domains -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [Field K] [Field L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

variable {A B D : Set X}

variable [CompactSpace X] [T2Space X]

theorem High.finite {P : Set X → Prop} (op : ∀ {U}, P U → IsOpen U)
    (hi : ∀ {U V}, P U → P V → P (U ∩ V)) (hz : ∀ {U}, P U → High U K)
    {ι : Type} (s : Set ι) (hs : s.Finite) (f : ι → Set X) (hf : ∀ i ∈ s, P (f i)) :
    High (⋃ i ∈ s, f i) K := by
  induction s, hs using Set.Finite.induction_on generalizing f with
  | empty => rw [Set.biUnion_empty]; exact High.empty _ _
  | @insert i s _ hs ih =>
    have h := hf i (Set.mem_insert _ _)
    have h' (j) (hj : j ∈ s) := hf j (Set.mem_insert_of_mem _ hj)
    rw [Set.biUnion_insert]
    refine High.union (op h) (isOpen_biUnion (fun j hj => op (h' j hj))) (hz h) (ih f h') ?_
    simp only [Set.inter_iUnion]
    exact ih _ (fun j hj => hi h (h' j hj))

theorem High.cover {P : Set X → Prop} (op : ∀ {U}, P U → IsOpen U)
    (hi : ∀ {U V}, P U → P V → P (U ∩ V)) (hz : ∀ {U}, P U → High U K)
    (h : ∀ x ∈ A, ∃ U, P U ∧ x ∈ U ∧ U ⊆ A) : High A K := by
  let s : Set (Set X) := {U | P U ∧ U ⊆ A}
  have he : A ⊆ ⋃ U ∈ s, U := by
    intro x hx
    obtain ⟨U,hu,hx,he⟩ := h x hx
    exact Set.mem_iUnion₂.mpr ⟨U,⟨hu,he⟩,hx⟩
  intro n
  have ht (z : Hc A K (n+5)) : z = 0 := by
    obtain ⟨x,rfl⟩ := (exactForms _ _ _).mkQ_surjective z
    obtain ⟨t,ht,hfin,hx⟩ := (closed x.val).isCompact.elim_finite_subcover_image
      (b := s) (c := id) (fun U hU => op hU.1) (Set.Subset.trans x.property.2 he)
    let B := ⋃ U ∈ t, U
    haveI : Subsingleton (Hc B K (n+5)) := High.finite op hi hz t hfin id
      (fun _ hU => (ht hU).1) n
    let i : B ⊆ A := Set.iUnion₂_subset fun _ hU => (ht hU).2
    let y : closedForms B K (n+5) := ⟨x.val,x.property.1,hx⟩
    exact (congrArg (extend i K _) (Subsingleton.elim (hc y) 0)).trans (map_zero _)
  exact ⟨fun x y => (ht x).trans (ht y).symm⟩

omit [CompactSpace X] [T2Space X] in
theorem chart_image {f : ambient ⟶ X} (hf : Topology.IsOpenEmbedding f)
    {U : Set Model} (ho : IsOpen U) (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    (hu : U.Nonempty) : Chart (f '' U) := by
  obtain ⟨e,he,_,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc
    (ho.interior_eq.symm ▸ hu) hb
  rw [ho.interior_eq] at he
  let g : Model ≃ₜ U := Homeomorph.unitBall.trans
    ((Homeomorph.setCongr he.symm).trans (e.image U).symm)
  let a := TopCat.ofHom (X := ambient) (Y := space U) ⟨g,g.continuous⟩
  let i := sub (X := ambient) U
  refine ⟨a ≫ i ≫ f,hf.comp ((sub_open (X := ambient) ho).comp g.isOpenEmbedding),?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(g x).property,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy⟩ := g.surjective ⟨x,hx⟩
  exact ⟨y,congrArg (fun z : U => f z.val) hy⟩

theorem Chart.high_subset (h : Chart B) (ho : IsOpen A) (i : A ⊆ B)
    (K : Type) [Field K] : High A K := by
  obtain ⟨f,hf,rfl⟩ := h
  let P (D : Set X) := ∃ U : Set Model, IsOpen U ∧ Convex ℝ U ∧ Bornology.IsBounded U ∧ f '' U = D
  refine High.cover (P := P) ?_ ?_ ?_ ?_
  · rintro _ ⟨U,hu,_,_,rfl⟩
    exact hf.isOpenMap _ hu
  · rintro _ _ ⟨U,hu,cu,bu,rfl⟩ ⟨V,hv,cv,_,rfl⟩
    exact ⟨U ∩ V,hu.inter hv,cu.inter cv,bu.subset Set.inter_subset_left,Set.image_inter hf.injective⟩
  · rintro _ ⟨U,hu,cu,bu,rfl⟩
    rcases U.eq_empty_or_nonempty with rfl|e
    · rw [Set.image_empty]
      exact High.empty X K
    exact (chart_image hf hu cu bu e).high K
  intro x hx
  obtain ⟨y,rfl⟩ := i hx
  obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp (ho.preimage hf.continuous) y hx
  exact ⟨_,⟨Metric.ball y r,Metric.isOpen_ball,convex_ball _ _,Metric.isBounded_ball,rfl⟩,
    ⟨_,Metric.mem_ball_self hr,rfl⟩,Set.image_subset_iff.mpr he⟩

/-- Sufficient local hypothesis for the degree-three duality argument. -/
def Atlas (X : TopCat.{0}) : Prop :=
  ∀ x : X, ∀ U, IsOpen U → x ∈ U → ∃ A, Chart A ∧ x ∈ A ∧ A ⊆ U

theorem Atlas.high (a : Atlas X) (ho : IsOpen A) (K : Type) [Field K] : High A K := by
  let P (D : Set X) := IsOpen D ∧ ∃ B, Chart B ∧ D ⊆ B
  refine High.cover (P := P) (fun h => h.1) ?_ ?_ ?_
  · rintro _ _ ⟨hu,B,hb,he⟩ ⟨hv,_⟩
    exact ⟨hu.inter hv,B,hb,Set.inter_subset_left.trans he⟩
  · rintro _ ⟨hu,B,hb,he⟩
    exact hb.high_subset hu he K
  intro x hx
  obtain ⟨U,hU,hu,i⟩ := a x _ ho hx
  exact ⟨U,⟨hU.opened,U,hU,Set.Subset.rfl⟩,hu,i⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
