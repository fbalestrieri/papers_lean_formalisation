import ConjectureE.GeometricCohomology.Restriction.ChartExhaustion

/-! # Supported cohomology on chart domains -/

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

open Metric
variable [CompactSpace X] [T2Space X]

omit [T2Space X] in
theorem extend_exhaustion (i : A ⊆ B)
    (h : ∀ D, IsCompact D → D ⊆ B → ∃ P, D ⊆ P ∧ P ⊆ B ∧
      ∃ j : A ⊆ P, Function.Bijective (extend j K (n+1))) :
    Function.Bijective (extend i K (n+1)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := (exactForms _ _ _).mkQ_surjective z
    obtain ⟨y,hy,hd⟩ := (hc_zero (Submodule.inclusion (closedForms_mono i) x)).mp hz
    obtain ⟨P,hP,_,j,hj⟩ := h _ (closed y).isCompact hy
    apply hj.1
    rw [map_zero]
    exact (hc_zero _).mpr ⟨y,hP,hd⟩
  · intro z
    obtain ⟨x,rfl⟩ := (exactForms _ _ _).mkQ_surjective z
    obtain ⟨P,hP,k,j,hj⟩ := h _ (closed x.val).isCompact x.property.2
    let u : closedForms P K (n+1) := ⟨x.val,x.property.1,hP⟩
    obtain ⟨v,hv⟩ := hj.2 (hc u)
    exact ⟨v,(extend_comp j k v).symm.trans (congrArg (extend k K _) hv)⟩

def Chart (A : Set X) : Prop :=
  ∃ f : ambient ⟶ X, Topology.IsOpenEmbedding f ∧ Set.range f = A

omit [CompactSpace X] [T2Space X] in
theorem Chart.opened (h : Chart A) : IsOpen A := by
  obtain ⟨_,hf,rfl⟩ := h
  exact hf.isOpen_range

omit [CompactSpace X] [T2Space X] in
theorem Chart.nonempty (h : Chart A) : A.Nonempty := by
  obtain ⟨_,_,rfl⟩ := h
  exact Set.range_nonempty _

omit [CompactSpace X] [T2Space X] in
theorem Chart.center (h : Chart A) {x : X} (hx : x ∈ A) :
    ∃ f : ambient ⟶ X, Topology.IsOpenEmbedding f ∧ Set.range f = A ∧ f 0 = x := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨v,rfl⟩ := hx
  let e : Model ≃ₜ Model := Homeomorph.addLeft v
  let g := TopCat.ofHom (X := ambient) (Y := ambient) ⟨e,e.continuous⟩ ≫ f
  refine ⟨g,hf.comp e.isOpenEmbedding,?_,?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨w,rfl⟩
      exact ⟨e w,rfl⟩
    rintro _ ⟨w,rfl⟩
    exact ⟨e.symm w,congrArg f (e.apply_symm_apply w)⟩
  change f (v + (0 : Model)) = f v
  rw [add_zero]

theorem Chart.point_bijective (h : Chart A) {x : X} (hx : x ∈ A)
    (K : Type) [Field K] (n : ℕ) :
    Function.Bijective (extend (Set.singleton_subset_iff.mpr hx) K (n+2)) := by
  obtain ⟨f,hf,rfl,rfl⟩ := h.center hx
  apply extend_exhaustion
  intro D hD hd
  have hc : IsCompact (f ⁻¹' D) := hf.isEmbedding.isCompact_iff.mpr (by
    rw [Set.image_preimage_eq_of_subset hd]; exact hD)
  obtain ⟨s,hs⟩ := hc.isBounded.subset_closedBall (0 : Model)
  let r := max s 0
  have hr : 0 ≤ r := le_max_right _ _
  let P := closedBall (0 : Model) r
  let i : {f 0} ⊆ f '' P := Set.singleton_subset_iff.mpr
    ⟨_,mem_closedBall_self hr,rfl⟩
  have he : f '' P ⊆ Set.range f := Set.image_subset_range _ _
  refine ⟨f '' P,?_,he,i,?_⟩
  · intro y hy
    obtain ⟨z,rfl⟩ := hd hy
    exact ⟨z,closedBall_subset_closedBall (le_max_left _ _) (hs hy),rfl⟩
  refine extend_bijective i (Four.inside hr) isClosed_singleton
    ((isCompact_closedBall _ _).image hf.continuous).isClosed hf he ?_ ?_
    (Four.ball_bijective hr K n)
  · intro y
    exact hf.injective.eq_iff
  intro y
  exact ⟨fun ⟨z,hz,he⟩ => hf.injective he ▸ hz,fun h => ⟨y,h,rfl⟩⟩

theorem Chart.point_iso (h : Chart A) {x : X} (hx : x ∈ A) (K : Type) [Field K] (n : ℕ) :
    Nonempty (Hc A K (n+2) ≃ₗ[K] Local ({(0 : Model)} : Set ambient) K (n+2)) := by
  obtain ⟨f,hf,rfl,rfl⟩ := h.center hx
  let q := square (X := X) (Y := ambient) (f := f) (A := {f 0}) (P := ({(0 : Model)} : Set ambient)) isClosed_singleton hf
    (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
    (fun _ => hf.injective.eq_iff)
  let a := LinearEquiv.ofBijective _ (h.point_bijective hx K n)
  let b := LinearEquiv.ofBijective _ (local_bijective (X := X) (A := {f 0}) isClosed_singleton K n)
  let c := LinearEquiv.ofBijective _ (q.excision K (n+1))
  exact ⟨a.symm.trans (b.symm.trans c)⟩

theorem Chart.low (h : Chart A) (K : Type) [Field K] : Subsingleton (Hc A K 3) := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨e⟩ := h.point_iso hx K 1
  haveI := Four.low K
  exact e.injective.subsingleton

theorem Chart.middle (h : Chart A) (K : Type) [Field K] : Nonempty (Hc A K 4 ≃ₗ[K] K) := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨e⟩ := h.point_iso hx K 2
  obtain ⟨e'⟩ := Four.middle K
  exact ⟨e.trans e'⟩

theorem Chart.high (h : Chart A) (K : Type) [Field K] (n : ℕ) :
    Subsingleton (Hc A K (n+5)) := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨e⟩ := h.point_iso hx K (n+3)
  haveI := Four.high K n
  exact e.injective.subsingleton

theorem Chart.bijective (h : Chart A) (g : Chart B) (i : A ⊆ B) (K : Type) [Field K] (n : ℕ) :
    Function.Bijective (extend i K (n+2)) := by
  obtain ⟨x,hx⟩ := h.nonempty
  let j := Set.singleton_subset_iff.mpr hx
  apply (Function.Bijective.of_comp_iff _ (h.point_bijective hx K n)).mp
  rw [show extend i K (n+2) ∘ extend j K (n+2) = extend (j.trans i) K (n+2)
    from funext (extend_comp j i)]
  exact g.point_bijective (i hx) K n

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
