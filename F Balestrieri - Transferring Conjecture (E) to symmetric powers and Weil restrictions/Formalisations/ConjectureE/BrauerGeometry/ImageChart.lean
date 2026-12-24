import ConjectureE.BrauerGeometry.ImageProjective

/-! # Agreeing projective charts on an étale cover -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct

namespace ConjectureE.BrauerGeometry.Image
open ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K : Type} [Field k] [Field K]
    {U V W X Y Z : Scheme.{0}} {p : Y ⟶ Spec (.of k)}
    {q : U ⟶ Spec (.of k)} {r : V ⟶ Spec (.of k)} {m d n : ℕ}

/-- A projective space over an étale chart, embedded over that chart in
a prescribed ambient projective space. -/
structure Chart (p : Y ⟶ Spec (.of k)) (m d : ℕ) where
  U : Scheme.{0}
  i : U ⟶ Y
  [etale : Etale i]
  q : U ⟶ Spec (.of k)
  «over» : i ≫ p = q
  embedding : overP q m ⟶ overP q d
  [closed : IsClosedImmersion embedding]
  embedding_first : embedding ≫ first q d = first q m

namespace Chart

attribute [instance] etale closed
variable (C D : Chart p m d)

/-- Agreement only on geometric points. The ambient projective coordinate
of a point in one chart appears in every other chart above its base. -/
def Agrees : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ overP C.q m)
    (u : Spec (.of K) ⟶ D.U), x ≫ first C.q m ≫ C.i = u ≫ D.i →
    ∃ z : Spec (.of K) ⟶ overP D.q m, z ≫ first D.q m = u ∧
      z ≫ D.embedding ≫ second D.q d = x ≫ C.embedding ≫ second C.q d

abbrev ambient : overP C.q d ⟶ overP p d := change C.i C.over d

abbrev map : overP C.q m ⟶ overP p d := C.embedding ≫ C.ambient

instance etale_ambient : Etale C.ambient :=
  MorphismProperty.of_isPullback (change_square C.i C.over d).flip C.etale

@[reassoc] theorem map_first : C.map ≫ first p d = first C.q m ≫ C.i := by
  rw [map,ambient,Category.assoc,change_first,← Category.assoc,C.embedding_first]

theorem match_point (h : C.Agrees D) [IsAlgClosed K]
    (x : Spec (.of K) ⟶ overP C.q m) (y : Spec (.of K) ⟶ overP D.q d)
    (e : x ≫ C.map = y ≫ D.ambient) :
    ∃ z : Spec (.of K) ⟶ overP D.q m, z ≫ D.embedding = y := by
  have he := congrArg (· ≫ first p d) e
  dsimp only at he
  rw [Category.assoc,C.map_first,Category.assoc,ambient,change_first] at he
  obtain ⟨z,hz,hz'⟩ := h K x (y ≫ first D.q d) (by rwa [Category.assoc])
  refine ⟨z,(overP_square D.q d).hom_ext ?_ ?_⟩
  · rw [Category.assoc,D.embedding_first,hz]
  have hs := congrArg (· ≫ second p d) e
  dsimp only at hs
  rw [map,ambient,ambient,Category.assoc,Category.assoc,change_second,
    Category.assoc,change_second] at hs
  rw [Category.assoc,hz',hs]

theorem geometric_of_field (K : Type) [Field K] (x : Spec (.of K) ⟶ W) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (z : Spec (.of L) ⟶ W)
      (u : Spec (.of L)), z u = x (IsLocalRing.closedPoint K) := by
  let L := AlgebraicClosure K
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  exact ⟨L,inferInstance,inferInstance,f ≫ x,IsLocalRing.closedPoint L,
    congrArg x (Subsingleton.elim _ _)⟩

theorem geometric_at (w : W) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (z : Spec (.of K) ⟶ W)
      (u : Spec (.of K)), z u = w := by
  obtain ⟨K,hK,hL,z,u,hu⟩ :=
    geometric_of_field (W.residueField w) (W.fromSpecResidueField w)
  exact ⟨K,hK,hL,z,u,hu.trans (Scheme.fromSpecResidueField_apply _ _)⟩

theorem preimage_subset (h : C.Agrees D) :
    D.ambient ⁻¹' Set.range C.map ⊆ Set.range D.embedding := by
  rintro y ⟨x,he⟩
  let sq := IsPullback.of_hasPullback C.map D.ambient
  obtain ⟨v,_,hy⟩ := Scheme.exists_preimage_of_isPullback sq x y he
  obtain ⟨K,_,_,z,u,hu⟩ := geometric_at v
  obtain ⟨w,hw⟩ := match_point C D h
    (z ≫ pullback.fst _ _) (z ≫ pullback.snd _ _) (by
      rw [Category.assoc,Category.assoc,sq.w])
  refine ⟨w u,?_⟩
  change (w ≫ D.embedding) u = y
  rw [hw,Scheme.Hom.comp_apply,hu,hy]

variable {ι : Sort*} (F : ι → Chart p m d)

/-- Joint surjectivity of the chart maps. -/
def Cover : Prop := ∀ y : Y, ∃ t : ι, y ∈ Set.range (F t).i

def support : Set (overP p d) := ⋃ t, Set.range (F t).map

theorem cover_ambient (hc : Cover F) (x : overP p d) :
    ∃ t : ι, x ∈ Set.range (F t).ambient := by
  obtain ⟨t,u,he⟩ := hc (first p d x)
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback
    (change_square (F t).i (F t).over d) x u he.symm
  exact ⟨t,z,hz⟩

theorem preimage_support (h : ∀ s t, (F s).Agrees (F t)) (t : ι) :
    (F t).ambient ⁻¹' support F = Set.range (F t).embedding := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [support,Set.preimage_iUnion]
    exact Set.iUnion_subset (fun s => preimage_subset (F s) (F t) (h s t))
  rintro _ ⟨x,rfl⟩
  exact Set.mem_iUnion.mpr ⟨t,x,rfl⟩

theorem closed_support (hc : Cover F) (h : ∀ s t, (F s).Agrees (F t)) :
    IsClosed (support F) := by
  have he : (support F)ᶜ = ⋃ t, (F t).ambient '' (Set.range (F t).embedding)ᶜ := by
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun t => ?_)
    · intro x hx
      obtain ⟨t,y,rfl⟩ := cover_ambient F hc x
      exact Set.mem_iUnion.mpr ⟨t,y,by rw [← preimage_support F h]; exact hx,rfl⟩
    rw [← preimage_support F h,← Set.preimage_compl]
    exact Set.image_preimage_subset _ _
  rw [← isOpen_compl_iff,he]
  refine isOpen_iUnion fun t => (F t).ambient.isOpenMap _ ?_
  exact (IsClosedImmersion.isClosedEmbedding (F t).embedding).isClosed_range.isOpen_compl

end Chart

end
end ConjectureE.BrauerGeometry.Image
