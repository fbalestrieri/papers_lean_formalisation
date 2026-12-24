import ConjectureE.ComparisonTheory.CurveModel

/-! # The surviving open part of the specified geometric fibre -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.ComparisonTheory.Curves
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}}
    {A R C : Type} [CommRing A] [CommRing R] [CommRing C] {k : Type} [Field k]
open TopologicalSpace

open Spread
variable {Ω : Type} [Field Ω] {E P M N H F G : Scheme.{0}}
open CurveMap

theorem line_smooth {p : B ⟶ space k} {f : X ⟶ B} (H : OpenLine p f) : Smooth f := by
  haveI := line_ft H.cart
  exact H.eq ▸ (inferInstance : Smooth (H.w ≫ H.j ≫ H.a))

theorem generic_meets [IsIntegral S] [Nonempty X] {η : space Ω ⟶ S} [IsDominant η]
    {a : X ⟶ S} [Smooth a] {e : Y ⟶ X} {q : Y ⟶ space Ω} (h : IsPullback e q a η) :
    Nonempty ↥Y := by
  obtain ⟨x,hx⟩ := ((genericPoint_spec S).mem_open_set_iff a.isOpenMap.isOpen_range).mpr
    (by simpa using Set.range_nonempty a)
  obtain ⟨y,-⟩ := Scheme.exists_preimage_of_isPullback h x (genericPoint (space Ω))
    (hx.trans (generic_image η).symm)
  exact ⟨y⟩

/-- An open in the parameter and an open in the total space preserve
a nonempty open in a specified generic geometric fibre. -/
theorem survivor [IsIntegral S] [Nonempty X] [Nonempty B]
    {η : space Ω ⟶ S} [IsDominant η] {m : V ⟶ S} {l : W ⟶ V} {q : W ⟶ space Ω}
    (h : IsPullback l q m η)
    (e : X ⟶ V) [IsOpenImmersion e] (i : B ⟶ S) [IsOpenImmersion i]
    (g : X ⟶ B) [Smooth g] (he : e ≫ m = g ≫ i) :
    ∃ (c : space Ω ⟶ B) (_ : c ≫ i = η) (D : Scheme.{0}) (_ : Nonempty D)
      (a : D ⟶ X) (b : D ⟶ space Ω) (j : D ⟶ W),
      IsPullback a b g c ∧ IsOpenImmersion j ∧ j ≫ l = a ≫ e ∧ j ≫ q = b := by
  have hr : Set.range η ⊆ Set.range i := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (genericPoint (space Ω)),generic_image]
    exact ((genericPoint_spec S).mem_open_set_iff i.isOpenMap.isOpen_range).mpr
      (by simpa using Set.range_nonempty i)
  let c := IsOpenImmersion.lift i η hr
  have hc : c ≫ i = η := IsOpenImmersion.lift_fac ..
  have H : IsPullback c (𝟙 _) i η := IsPullback.of_vert_isIso_mono ⟨by rw [hc,Category.id_comp]⟩
  have hd := (IsPullback.of_hasPullback g c).paste_vert H
  rw [Category.comp_id] at hd
  haveI := generic_meets hd
  rw [← he] at hd
  obtain ⟨j,hj,hj'⟩ := upper_square h hd
  refine ⟨c,hc,pullback g c,inferInstance,_,_,j,.of_hasPullback g c,?_,hj.w.symm,hj'⟩
  exact MorphismProperty.of_isPullback hj inferInstance

/-- A relative cover on a smooth parameter space, with an explicit
comparison to a prescribed open in its starting fibre. -/
structure Extension (d : Y ⟶ T) (η : space Ω ⟶ T) (k : W ⟶ Y) (p : W ⟶ space Ω) where
  G : Stage η
  R : Scheme.{0}
  i : R ⟶ G.base
  [openBase : IsOpenImmersion i]
  V : Scheme.{0}
  g : V ⟶ R
  v : V ⟶ pullback d G.down
  [etale : Etale v]
  eq : v ≫ pullback.snd d G.down = g ≫ i
  [smooth : Smooth (g ≫ i ≫ G.down)]
  q : R ⟶ space ℚ
  chart : OpenLine q g
  c : space Ω ⟶ R
  hc : c ≫ i = G.pt
  D : Scheme.{0}
  [nonempty : Nonempty D]
  a : D ⟶ V
  b : D ⟶ space Ω
  j : D ⟶ W
  [restriction : IsOpenImmersion j]
  cart : IsPullback a b g c
  fst : j ≫ k = a ≫ v ≫ pullback.fst d G.down
  snd : j ≫ p = b

attribute [instance] Extension.openBase Extension.etale Extension.smooth Extension.nonempty
  Extension.restriction

end
end ConjectureE.ComparisonTheory.Curves
