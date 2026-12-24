import ConjectureE.ComparisonTheory.CommonEtale
import ConjectureE.ComparisonTheory.PointedChange
import ConjectureE.ComparisonTheory.GeometricEtale
import ConjectureE.ComparisonTheory.LineSquare

/-! # An étale neighbourhood over a varying curve and its coordinate -/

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
open CurveMap SpreadCover

theorem pointed_square {η : space Ω ⟶ T} (G : Stage η) {r : D ⟶ T}
    {b : Y ⟶ D} {a : L ⟶ Z} {j : L ⟶ Y} {i : Z ⟶ D} {p : Z ⟶ space Ω}
    (hi : IsPullback i p r η) (hj : IsPullback j a b i) :
    ∃ m : pullback (b ≫ r) G.down ⟶ pullback r G.down,
      IsPullback (pullback.fst (b ≫ r) G.down) m b (pullback.fst r G.down) ∧
        m ≫ pullback.snd r G.down = pullback.snd (b ≫ r) G.down ∧
          IsPullback (liftPoint (hj.paste_vert hi) G) a m (liftPoint hi G) := by
  have H := hj.paste_vert hi
  let d := pullback.fst (b ≫ r) G.down
  let e := pullback.fst r G.down
  have ht := IsPullback.of_hasPullback r G.down
  obtain ⟨m,hm,hm'⟩ := upper_square ht (IsPullback.of_hasPullback (b ≫ r) G.down)
  refine ⟨m,hm,hm',?_⟩
  have hh' : IsPullback (liftPoint H G ≫ d) a b (liftPoint hi G ≫ e) := by
    rw [liftPoint_fst,liftPoint_fst]; exact hj
  apply hh'.of_right _ hm
  apply ht.hom_ext
  · rw [Category.assoc,← hm.w,← Category.assoc,liftPoint_fst,Category.assoc,
      liftPoint_fst,hj.w]
  · rw [Category.assoc,hm',liftPoint_snd,Category.assoc,Category.assoc,liftPoint_snd]

theorem two_loci [IsAffine T] [IsAffine Y] [IsAffine D] [IsIntegral T]
    {η : space Ω ⟶ T} [IsDominant η] (G : Stage η) (s : T ⟶ space ℚ)
    [LocallyOfFiniteType s] {r : D ⟶ T} [Smooth r]
    {b : Y ⟶ D} [LocallyOfFiniteType b] {a : L ⟶ Z} [Etale a] {j : L ⟶ Y}
    {i : Z ⟶ D} {p : Z ⟶ space Ω} (hi : IsPullback i p r η) (hj : IsPullback j a b i)
    {w : W ⟶ L} [Etale w] [Nonempty W]
    [IsAffine V] {l : W ⟶ V} {u : V ⟶ pullback (b ≫ r) G.down}
    [LocallyOfFiniteType u] (h : IsPullback l w u (liftPoint (hj.paste_vert hi) G)) :
    ∃ (m : pullback (b ≫ r) G.down ⟶ pullback r G.down),
      m ≫ pullback.snd r G.down = pullback.snd (b ≫ r) G.down ∧
      ∃ (U : Scheme.{0}) (_ : IsAffine U) (_ : Nonempty U) (e : U ⟶ V),
        IsOpenImmersion e ∧ Etale (e ≫ u) ∧ Etale (e ≫ u ≫ m) ∧
          Smooth ((e ≫ u ≫ m) ≫ pullback.snd r G.down ≫ G.down) := by
  haveI : IsDominant (G.pt ≫ G.down) := by rw [G.eq];infer_instance
  haveI := IsDominant.of_comp G.pt G.down
  haveI := LocallyOfFiniteType.isLocallyNoetherian s
  haveI := LocallyOfFiniteType.isLocallyNoetherian G.down
  haveI := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd r G.down)
  haveI := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (b ≫ r) G.down)
  haveI : IsAffine (pullback r G.down) := .of_isPullback (.of_hasPullback ..)
  haveI : IsAffine (pullback (b ≫ r) G.down) := .of_isPullback (.of_hasPullback ..)
  obtain ⟨m,hm,hb,hs⟩ := pointed_square G hi hj
  haveI : LocallyOfFiniteType m := MorphismProperty.of_isPullback hm inferInstance
  let x := Classical.arbitrary W
  refine ⟨m,hb,common_etale G.down s _ m u (l x)
    (geometric_etale h (liftPoint_cart (hj.paste_vert hi) G) ⟨x,rfl⟩)
    (geometric_etale (h.paste_vert hs) (liftPoint_cart hi G) ⟨x,rfl⟩) ?_⟩
  rw [← Scheme.Hom.comp_apply,hb,← Category.assoc,h.w,Category.assoc,liftPoint_snd]
  change G.pt _ = _
  exact (congrArg G.pt (Subsingleton.elim _ _)).trans (generic_image G.pt)

end
end ConjectureE.ComparisonTheory.Curves
