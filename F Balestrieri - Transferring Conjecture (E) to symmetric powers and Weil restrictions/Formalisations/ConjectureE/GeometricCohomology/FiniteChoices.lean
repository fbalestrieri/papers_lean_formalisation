import ConjectureE.GeometricCohomology.CochainSheaf
import Mathlib.Topology.EMetricSpace.Paracompact

/-! # Locally finite choices for compatible families of cochains -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.SingularSheaf

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}
    {F G H : X.Sheaf (ModuleCat.{0} K)} {x : X} {V W : Opens X}

open Cohomology Excision
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

/-- Given one neighbourhood per point, select a neighbourhood at
each point so that locally only finitely many indices occur and
all of the corresponding original neighbourhoods contain the centre. -/
theorem finite_choices {A : Type} [TopologicalSpace A] [ParacompactSpace A] [RegularSpace A]
    (V : A → Set A) (hv : ∀ a, V a ∈ 𝓝 a) :
    ∃ k : A → A, ∀ x, ∃ J : Set A, J.Finite ∧
      (∀ i ∈ J, x ∈ V i) ∧ ∀ᶠ y in 𝓝 x, k y ∈ J := by
  choose C hc hcl hsub using fun a => exists_mem_nhds_isClosed_subset (hv a)
  obtain ⟨W,_,hcover,hfin,hw⟩ :=
    precise_refinement (fun a => interior (C a)) (fun _ => isOpen_interior)
      (Set.iUnion_eq_univ_iff.mpr (fun x => ⟨x,mem_interior_iff_mem_nhds.mpr (hc x)⟩))
  choose k hk using Set.iUnion_eq_univ_iff.mp hcover
  refine ⟨k,fun x => ?_⟩
  obtain ⟨N,hn,hN⟩ := hfin x
  let J := {i | (W i ∩ N).Nonempty}
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ J, y ∈ C i → x ∈ V i := by
    apply (eventually_all_finite hN).mpr
    intro i _
    by_cases h : x ∈ V i
    · exact Eventually.of_forall (fun _ _ => h)
    filter_upwards [(hcl i).isOpen_compl.mem_nhds (mt (fun h' => hsub i h') h)] with y hy
    exact fun h' => (hy h').elim
  refine ⟨{i | i ∈ J ∧ x ∈ V i},hN.subset (fun _ hi => hi.1),fun _ hi => hi.2,?_⟩
  filter_upwards [hn,he] with y hy h'
  have hj : k y ∈ J := ⟨y,hk y,hy⟩
  exact ⟨hj,h' _ hj (interior_subset (hw _ (hk y)))⟩

theorem finite_choices_open [MetrizableSpace X] {S : Set X} (hs : IsOpen S)
    (V : S → Opens X) (hv : ∀ a : S, a.val ∈ V a) :
    ∃ k : S → S, ∀ x : S, ∃ (J : Set S) (W : Opens X), J.Finite ∧
      (∀ i ∈ J, x.val ∈ V i) ∧ x.val ∈ W ∧ (W : Set X) ⊆ S ∧
      ∀ y : S, y.val ∈ W → k y ∈ J := by
  letI := TopologicalSpace.metrizableSpaceMetric S
  obtain ⟨k,hk⟩ := finite_choices (fun a : S => Subtype.val ⁻¹' (V a : Set X))
    (fun a => ((V a).isOpen.preimage continuous_subtype_val).mem_nhds (hv a))
  refine ⟨k,fun x => ?_⟩
  obtain ⟨J,hJ,hv',he⟩ := hk x
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp he
  refine ⟨J,⟨Subtype.val '' U,hs.isOpenMap_subtype_val U ho⟩,hJ,hv',
    ⟨x,hx,rfl⟩,Set.image_subset_iff.mpr (fun y _ => y.property),?_⟩
  rintro y ⟨z,hz,hzy⟩
  exact show k y ∈ J from (Subtype.ext hzy : z = y) ▸ (show k z ∈ J from hu hz)

end Node.SingularSheaf

end
end ConjectureE.GeometricCohomology
