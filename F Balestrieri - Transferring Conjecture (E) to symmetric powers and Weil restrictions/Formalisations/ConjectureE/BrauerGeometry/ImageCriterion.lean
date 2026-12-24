import ConjectureE.BrauerGeometry.ImageFibre

/-! # Detecting split projective fibres on geometric points -/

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

/-- Geometric points over all algebraically closed extensions detect
inclusion of images, even without finite type assumptions. -/
theorem range_of_geometric {a : X ⟶ Z} {b : Y ⟶ Z}
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (z : Spec (.of L) ⟶ Z),
      (∃ x, x ≫ a = z) → ∃ y, y ≫ b = z) : Set.range a ⊆ Set.range b := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨L,_,_,t,u,hu⟩ := Chart.geometric_at x
  obtain ⟨y,hy⟩ := h L (t ≫ a) ⟨t,rfl⟩
  exact ⟨y u,(congrArg (fun f => f u) hy).trans (congrArg a hu)⟩

theorem reduced_smooth (p : Y ⟶ Spec (.of k)) [Smooth p] :
    AlgebraicGeometry.IsReduced Y := by
  haveI := PowerFree.geometric_reduced p
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian p

variable (j : X ⟶ overP p d) (y : Spec (.of K) ⟶ Y)
    (e : Proj (projGrading K m) ⟶ Proj (projGrading K d))
local notation "𝒇" => pullback.fst y (j ≫ first p d)
local notation "𝒈" => pullback.snd y (j ≫ first p d)

/-- Agreement of the geometric fibre and a projective embedding identifies
the scheme over the original field. -/
theorem split_of_geometric [IsClosedImmersion j] [Smooth (j ≫ first p d)]
    [IsClosedImmersion e] (he : e ≫ projectiveStructure K d = projectiveStructure K m)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (z : Spec (.of L) ⟶ Proj (projGrading K d)),
      (∃ w, w ≫ e = z) ↔ ∃ x, x ≫ fibreEmbedding j y = z) :
    Nonempty (Over.mk (projectiveStructure K m) ≅ Over.mk 𝒇) := by
  have hs : Set.range e = Set.range (fibreEmbedding j y) :=
    Set.Subset.antisymm (range_of_geometric (fun L _ _ z => (h L z).mp))
      (range_of_geometric (fun L _ _ z => (h L z).mpr))
  haveI := ProjectiveSpace.smooth K m
  haveI := reduced_smooth (projectiveStructure K m)
  haveI := reduced_smooth 𝒇
  obtain ⟨a,ha,ha'⟩ := reduced_iso hs
  refine ⟨Over.isoMk (asIso a) ?_⟩
  change a ≫ 𝒇 = projectiveStructure K m
  rw [← fibreEmbedding_first j y,← Category.assoc,ha',he]

theorem fibre_iff (z : Z ⟶ Proj (projGrading K d)) :
    (∃ x, x ≫ fibreEmbedding j y = z) ↔ ∃ x, x ≫ j = z ≫ fibreP p y d := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x ≫ 𝒈,by rw [Category.assoc,Category.assoc,fibreEmbedding_second]⟩
  rintro ⟨x,hx⟩
  have sq := fibreEmbedding_square j y
  exact ⟨sq.lift _ _ hx.symm,sq.lift_fst _ _ _⟩

/-- The projective fibre equation can be checked in any one chart through
the chosen point, with no choice of global coordinates on the source. -/
theorem Chart.Realizes.fibre_iff {C : Chart p m d} (h : C.Realizes j)
    {s : Z ⟶ Spec (.of K)} {u : Z ⟶ C.U} (hu : u ≫ C.i = s ≫ y)
    (z : Z ⟶ Proj (projGrading K d)) (hz : z ≫ projectiveStructure K d = s) :
    (∃ x, x ≫ fibreEmbedding j y = z) ↔
      ∃ x : Z ⟶ overP C.q m, x ≫ first C.q m = u ∧
        x ≫ C.embedding ≫ second C.q d = z ≫ reduceScalars (y ≫ p) d := by
  obtain ⟨v,hv,he⟩ := h
  have hf : v ≫ j ≫ second p d = C.embedding ≫ second C.q d := by
    rw [← Category.assoc,he,map,ambient,Category.assoc,change_second]
  rw [Image.fibre_iff]
  constructor
  · rintro ⟨x,hx⟩
    have H : x ≫ j ≫ first p d = u ≫ C.i := by
      rw [← Category.assoc,hx,Category.assoc,fibreP_first,← Category.assoc,hz,hu]
    refine ⟨hv.lift _ _ H,hv.lift_snd _ _ _,?_⟩
    rw [← hf,← Category.assoc,hv.lift_fst,← Category.assoc,hx,Category.assoc,
      fibreP_second]
  rintro ⟨x,hx,hx'⟩
  refine ⟨x ≫ v,(overP_square p d).hom_ext ?_ ?_⟩
  · rw [Category.assoc,Category.assoc,hv.w,← Category.assoc,hx,hu,
      Category.assoc,fibreP_first,← Category.assoc,hz]
  rw [Category.assoc,Category.assoc,hf,hx',Category.assoc,fibreP_second]

/-- Comparison with the chart at one test point of the field extension. -/
def Chart.Matches (C : Chart p m d) (y : Spec (.of K) ⟶ Y)
    (e : Proj (projGrading K m) ⟶ Proj (projGrading K d))
    {L : Type} [Field L] (s : Spec (.of L) ⟶ Spec (.of K)) (u : Spec (.of L) ⟶ C.U) :
    Prop :=
  ∀ z : Spec (.of L) ⟶ Proj (projGrading K d), z ≫ projectiveStructure K d = s →
    ((∃ w, w ≫ e = z) ↔ ∃ x : Spec (.of L) ⟶ overP C.q m, x ≫ first C.q m = u ∧
      x ≫ C.embedding ≫ second C.q d = z ≫ reduceScalars (y ≫ p) d)

theorem split_of_chart [IsClosedImmersion j] [Smooth (j ≫ first p d)]
    [IsClosedImmersion e] (he : e ≫ projectiveStructure K d = projectiveStructure K m)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (s : Spec (.of L) ⟶ Spec (.of K)),
      ∃ (C : Chart p m d), C.Realizes j ∧ ∃ (u : Spec (.of L) ⟶ C.U),
        u ≫ C.i = s ≫ y ∧ C.Matches y e s u) :
    Nonempty (Over.mk (projectiveStructure K m) ≅ Over.mk 𝒇) := by
  apply split_of_geometric j y e he
  intro L _ _ z
  obtain ⟨C,hC,u,hu,hm⟩ := h L (z ≫ projectiveStructure K d)
  exact (hm z rfl).trans (hC.fibre_iff j y hu z rfl).symm

theorem split_of_fixed_chart [IsClosedImmersion j] [Smooth (j ≫ first p d)]
    [IsClosedImmersion e] (he : e ≫ projectiveStructure K d = projectiveStructure K m)
    {C : Chart p m d} (hC : C.Realizes j)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (s : Spec (.of L) ⟶ Spec (.of K)),
      ∃ (u : Spec (.of L) ⟶ C.U), u ≫ C.i = s ≫ y ∧ C.Matches y e s u) :
    Nonempty (Over.mk (projectiveStructure K m) ≅ Over.mk 𝒇) :=
  split_of_chart j y e he fun L _ _ s => ⟨C,hC,h L s⟩

end
end ConjectureE.BrauerGeometry.Image
