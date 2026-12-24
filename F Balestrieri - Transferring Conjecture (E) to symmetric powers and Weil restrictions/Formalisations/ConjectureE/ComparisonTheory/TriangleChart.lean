import ConjectureE.ComparisonTheory.KummerInjection

/-! # Triangles on a model and their geometric fibres -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Spread
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {Ω : Type} [Field Ω] {X Y S T V W : Scheme.{0}}
    {P Q L M : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω} {i : Y ⟶ X}
    {η : space Ω ⟶ S}

variable {U U₁ U₂ U₃ : X.Etale} {D D₁ D₂ D₃ : Y.Etale}
    {E E₁ E₂ E₃ : T.Etale} {j : T ⟶ Y} {n : ℕ}

open Link
variable {s t : U₁ ⟶ U} {l m r : U₂ ⟶ U₁}

/-- We ask for factorisation on all scheme-valued points, so that
the same chart will continue to work after any base change. -/
def Triangles (s t : U₁ ⟶ U) (l m r : U₂ ⟶ U₁) : Prop :=
  ∀ ⦃Z : Scheme.{0}⦄ (f g k : Z ⟶ U₁.left),
    f ≫ t.left = g ≫ s.left → f ≫ s.left = k ≫ s.left → g ≫ t.left = k ≫ t.left →
    ∃ a : Z ⟶ U₂.left, a ≫ l.left = f ∧ a ≫ m.left = g ∧ a ≫ r.left = k

theorem Triangles.spans (h : Triangles s t l m r) : Edges.Spans s t l m r := by
  intro B f g k h₁ h₂ h₃
  obtain ⟨a,ha,hb,hc⟩ := h f.left g.left k.left
    (congrArg (fun z => z.left) h₁) (congrArg (fun z => z.left) h₂)
    (congrArg (fun z => z.left) h₃)
  have he : a ≫ U₂.hom = B.hom := by
    rw [← MorphismProperty.Over.w l,← Category.assoc,ha,MorphismProperty.Over.w]
  exact ⟨MorphismProperty.Over.homMk a he, MorphismProperty.Over.Hom.ext ha,
    MorphismProperty.Over.Hom.ext hb,MorphismProperty.Over.Hom.ext hc⟩

theorem triangle_chart [IsAffine S] (p : X ⟶ S) [IsSeparated p]
    [IsAffine U.left] [IsAffine U₁.left] (s t : U₁ ⟶ U) :
    ∃ (R : X.Etale) (_ : IsAffine R.left) (l m r : R ⟶ U₁),
      l ≫ t = m ≫ s ∧ l ≫ s = r ≫ s ∧ m ≫ t = r ≫ t ∧ Triangles s t l m r := by
  let a := pullback.fst t s
  let b := pullback.snd t s
  let e := pair (a ≫ s) (b ≫ t)
  let d := pair s t
  let c := pullback.fst e d
  let r := pullback.snd e d
  haveI := affine_pairs p U
  haveI := affine_product t s
  have h : c ≫ e = r ≫ d := pullback.condition
  have he : e ≫ left U = a ≫ s := pair_left ..
  have he' : e ≫ right U = b ≫ t := pair_right ..
  have hd : d ≫ left U = s := pair_left ..
  have hd' : d ≫ right U = t := pair_right ..
  refine ⟨_,affine_product e d,c ≫ a,c ≫ b,r,?_,?_,?_,?_⟩
  · rw [Category.assoc,Category.assoc,show a ≫ t = b ≫ s from pullback.condition]
  · rw [Category.assoc,← he,← Category.assoc,h,Category.assoc,hd]
  · rw [Category.assoc,← he',← Category.assoc,h,Category.assoc,hd']
  intro Z f g k h₁ h₂ h₃
  let z := (left_square t s).lift f g h₁
  have hx : z ≫ a.left = f := (left_square t s).lift_fst ..
  have hy : z ≫ b.left = g := (left_square t s).lift_snd ..

  have hz : z ≫ e.left = k ≫ d.left := by
    apply (left_square (toTop U) (toTop U)).hom_ext
    · change _ ≫ (left U).left = _ ≫ (left U).left
      rw [Category.assoc,Category.assoc,
        show e.left ≫ (left U).left = a.left ≫ s.left from congrArg (fun v => v.left) he,
        show d.left ≫ (left U).left = s.left from congrArg (fun v => v.left) hd,
        ← Category.assoc,hx,h₂]
    · change _ ≫ (right U).left = _ ≫ (right U).left
      rw [Category.assoc,Category.assoc,
        show e.left ≫ (right U).left = b.left ≫ t.left from congrArg (fun v => v.left) he',
        show d.left ≫ (right U).left = t.left from congrArg (fun v => v.left) hd',
        ← Category.assoc,hy,h₃]
  let w := (left_square e d).lift z k hz
  have hw : w ≫ c.left = z := (left_square e d).lift_fst ..
  exact ⟨w, (Category.assoc w c.left a.left).symm.trans
    ((congrArg (· ≫ a.left) hw).trans hx), (Category.assoc w c.left b.left).symm.trans
    ((congrArg (· ≫ b.left) hw).trans hy), (left_square e d).lift_snd ..⟩

end
end ConjectureE.SheafLift.Spread
