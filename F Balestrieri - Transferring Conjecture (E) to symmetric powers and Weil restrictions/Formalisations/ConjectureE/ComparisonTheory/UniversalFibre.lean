import ConjectureE.ComparisonTheory.Refinement
import ConjectureE.ComparisonTheory.RationalModel

/-! # A complex fibre whose affine étale neighbourhoods spread -/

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

open SmoothDimension
variable {p : B ⟶ space ℂ} {f : X ⟶ B}

theorem line_dimension {p : B ⟶ space k} {a : S ⟶ B} {v : S ⟶ space (Polynomial k)}
    (H : IsPullback a v p (line k)) : SmoothOfRelativeDimension 1 a :=
  MorphismProperty.of_isPullback H.flip (show SmoothOfRelativeDimension 1 (line k) from
    Hypersurface.line_dimension k)

theorem family_dimension (H : OpenLine p f) : SmoothOfRelativeDimension 1 f := by
  haveI := line_dimension H.cart
  have he : (H.w ≫ H.j) ≫ H.a = f := (Category.assoc ..).trans H.eq
  exact he ▸ (smoothOfRelativeDimension_comp 0 1 (H.w ≫ H.j) H.a)

theorem Model.spread_fibre [IsAffine B] [Smooth p] {t : X ⟶ S} [Etale t] {a : S ⟶ B}
    (M : Model a t) [IsIntegral M.T] {y : space ℂ ⟶ B} [IsDominant (y ≫ M.i)]
    (hy : y ≫ p = 𝟙 _) {r : F ⟶ X} {b : F ⟶ space ℂ}
    (h : IsPullback r b (t ≫ a) y) [IsAffine W] [Nonempty W] (w : W ⟶ F) [Etale w] :
    Nonempty (Refinement p (t ≫ a) y r b w) := by
  let K := IsPullback.of_hasPullback a y
  obtain ⟨m,hm,hm'⟩ := upper_square K h
  haveI : Etale m := MorphismProperty.of_isPullback hm inferInstance
  obtain ⟨L⟩ := extend_cover M.cart (K.paste_horiz M.base) (hm.paste_horiz M.total) w
  rw [hm'] at L
  exact L.refinement hy M.square h

/-- For one complex fibre, *every* affine étale neighbourhood of a
nonempty open part spreads after a pointed étale change of base. -/
theorem universal_fibre [IsAffine B] [IsIntegral B] [Smooth p] [IsAffine X] [IsIntegral X]
    (H : OpenLine p f) :
    ∃ (y : space ℂ ⟶ B) (_ : y ≫ p = 𝟙 _) (F : Scheme.{0}) (_ : Nonempty F)
      (r : F ⟶ X) (b : F ⟶ space ℂ), IsPullback r b f y ∧
        ∀ {W : Scheme.{0}} [IsAffine W] [Nonempty W] (w : W ⟶ F) [Etale w],
          Nonempty (Refinement p f y r b w) := by
  let t := H.w ≫ H.j
  have he : t ≫ H.a = f := (Category.assoc ..).trans H.eq
  obtain ⟨M,hT,hi⟩ := rational_model H.cart t
  haveI := line_smooth H
  haveI : IsDominant f := ⟨f.isOpenMap.isOpen_range.dense (Set.range_nonempty f)⟩
  obtain ⟨x,hx,hx'⟩ := generic_section M.p (f ≫ p) (f ≫ M.i)
  let y := x ≫ f
  haveI : IsDominant (y ≫ M.i) := by rw [Category.assoc];exact hx'
  have hy : y ≫ p = 𝟙 _ := (Category.assoc ..).trans hx
  let s := pullback.lift x (𝟙 _) (show x ≫ f = 𝟙 _ ≫ y by rw [Category.id_comp])
  let J := IsPullback.of_hasPullback f y
  refine ⟨y,hy,pullback f y,⟨s (IsLocalRing.closedPoint ℂ)⟩,_,_,J,?_⟩
  intro W _ _ w _
  have K : IsPullback (pullback.fst f y) (pullback.snd f y) (t ≫ H.a) y := by
    rw [he];exact J
  have L := M.spread_fibre hy K w
  exact (congrArg (fun z => Nonempty (Refinement p z y (pullback.fst f y)
    (pullback.snd f y) w)) he).mp L

end
end ConjectureE.ComparisonTheory.Curves
