import ConjectureE.GeometricCohomology.Restriction.Potential

/-! # Product neighborhoods for connected vertical slices -/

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

open Support

namespace Tube
variable {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    {Ω : Set (M × N)} {I : Set M} {J : Set N} {z : M} {b : N}

def slice (Ω : Set (M × N)) (b : N) : Set M := {z | (z,b) ∈ Ω}

def vert (Ω : Set (M × N)) (b : N) : space (slice Ω b) ⟶ space Ω :=
  TopCat.ofHom ⟨fun x => ⟨(x.val,b),x.property⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

def row (h : ∀ b ∈ J, (z,b) ∈ Ω) : space J ⟶ space Ω :=
  TopCat.ofHom ⟨fun y => ⟨(z,y.val),h _ y.property⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

abbrev prod (I : Set M) (J : Set N) := TopCat.of (I × J)

def box (h : I ×ˢ J ⊆ Ω) : prod I J ⟶ space Ω :=
  TopCat.ofHom ⟨fun p => ⟨(p.1.val,p.2.val),h ⟨p.1.property,p.2.property⟩⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

omit [NormedSpace ℝ M] [NormedSpace ℝ N] in
theorem box_open (ho : IsOpen Ω) (hI : IsOpen I) (hJ : IsOpen J) (h : I ×ˢ J ⊆ Ω) :
    Topology.IsOpenEmbedding (box h) :=
  Topology.IsOpenEmbedding.of_comp _ ho.isOpenEmbedding_subtypeVal
    (hI.isOpenEmbedding_subtypeVal.prodMap hJ.isOpenEmbedding_subtypeVal)

omit [NormedSpace ℝ M] [NormedSpace ℝ N] in
theorem slice_connected (hJ : PathConnectedSpace J)
    (h : ∀ b ∈ J, (z,b) ∈ Ω) (hp : ∀ y ∈ Ω, y.2 ∈ J)
    (hc : ∀ b ∈ J, PathConnectedSpace (slice Ω b)) : PathConnectedSpace Ω := by
  let g (x : Ω) : J := ⟨x.val.2,hp _ x.property⟩
  have he (x : Ω) : Joined x (row h (g x)) := by
    haveI := hc _ (g x).property
    let a : slice Ω x.val.2 := ⟨x.val.1,x.property⟩
    let c : slice Ω x.val.2 := ⟨z,h _ (g x).property⟩
    obtain ⟨p⟩ := PathConnectedSpace.joined a c
    exact ⟨p.map (vert Ω x.val.2).hom.continuous⟩
  rw [pathConnectedSpace_iff]
  refine ⟨⟨row h (Classical.arbitrary J)⟩,fun x y => (he x).trans (Joined.trans ?_ (he y).symm)⟩
  obtain ⟨p⟩ := PathConnectedSpace.joined (g x) (g y)
  exact ⟨p.map (row h).hom.continuous⟩

theorem neighborhood (ho : IsOpen Ω) (hj : IsOpen J) (hb : b ∈ J) {x : M}
    (h : JoinedIn (slice Ω b) x z) :
    ∃ (U : Set M) (V : Set N), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ z ∈ U ∧ b ∈ V ∧
      V ⊆ J ∧ U ×ˢ V ⊆ Ω ∧ PathConnectedSpace U ∧ ContractibleSpace V := by
  obtain ⟨p,hp⟩ := h
  have he : Set.range p ×ˢ {b} ⊆ Ω := by
    rintro ⟨_,_⟩ ⟨⟨t,rfl⟩,h⟩
    dsimp at h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact hp t
  obtain ⟨U,V,hU,hV,hu,hv,hi⟩ := generalized_tube_lemma
    (isCompact_range p.continuous) isCompact_singleton ho he
  have hx : x ∈ U := hu ⟨0,p.source⟩
  have hz : z ∈ pathComponentIn U x := ⟨p,fun t => hu ⟨t,rfl⟩⟩
  obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp (hV.inter hj) b ⟨hv (Set.mem_singleton _),hb⟩
  exact ⟨pathComponentIn U x,Metric.ball b r,hU.pathComponentIn _,Metric.isOpen_ball,
    mem_pathComponentIn_self hx,hz,Metric.mem_ball_self hr,he.trans Set.inter_subset_right,
    fun _ e => hi ⟨pathComponentIn_subset e.1,(he e.2).1⟩,
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponentIn hx),
    (convex_ball _ _).contractibleSpace ⟨_,Metric.mem_ball_self hr⟩⟩

omit [NormedSpace ℝ M] [NormedSpace ℝ N] in
theorem box_potential (i : I ×ˢ J ⊆ Ω) [ContractibleSpace J]
    {x : SC (space Ω) K 1} (hx : deriv x = 0)
    (h : ∀ b ∈ J, ∃ u, Potential (cut (vert Ω b) K 1 x) u) :
    ∃ u, Potential (cut (box i) K 1 x) u := by
  obtain ⟨b,⟨H⟩⟩ := id_nullhomotopic J
  obtain ⟨u,hu⟩ := h _ b.property
  let f : prod I J ⟶ space (slice Ω b.val) :=
    TopCat.ofHom ⟨fun p => ⟨p.1.val,i ⟨p.1.property,b.property⟩⟩,
      (continuous_subtype_val.comp continuous_fst).subtype_mk _⟩
  let g : prod I J ⟶ space Ω := f ≫ vert Ω b.val
  let he : TopCat.Homotopy (box i) g :=
    { toContinuousMap :=
        ⟨fun p => ⟨(p.2.1.val,(H (p.1,p.2.2)).val),i ⟨p.2.1.property,(H _).property⟩⟩,
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_subtype_val.comp
              (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).subtype_mk _⟩
      map_zero_left p := by
        apply Subtype.ext
        exact Prod.ext rfl (congrArg Subtype.val (H.map_zero_left p.2))
      map_one_left p := by
        apply Subtype.ext
        exact Prod.ext rfl (congrArg Subtype.val (H.map_one_left p.2)) }
  have hv : Potential (cut g K 1 x) (u ∘ f) := by
    unfold g
    rw [cut_comp]
    exact hu.pull _
  exact potential_homotopy hx he.symm hv

end Tube
end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
