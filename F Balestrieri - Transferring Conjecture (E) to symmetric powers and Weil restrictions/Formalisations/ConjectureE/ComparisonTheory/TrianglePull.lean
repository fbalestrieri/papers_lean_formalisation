import ConjectureE.ComparisonTheory.TriangleChart

/-! # Stability of the triangle test under base change -/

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
variable {a : Link i D U} {b : Link i D₁ U₁} {c : Link i D₂ U₂}
    {s t : U₁ ⟶ U} {l m r : U₂ ⟶ U₁}
    {f g : D₁ ⟶ D} {l' m' r' : D₂ ⟶ D₁}

theorem Triangles.pull (h : Triangles s t l m r)
    (hb : b.Cartesian) (hc : c.Cartesian)
    (hs : Rel b a s f) (ht : Rel b a t g)
    (hl : Rel c b l l') (hm : Rel c b m m') (hr : Rel c b r r') :
    Triangles f g l' m' r' := by
  intro Z x y z h₁ h₂ h₃
  have H (u v : Z ⟶ D₁.left) {j k : U₁ ⟶ U} {j' k' : D₁ ⟶ D}
      (hj : Rel b a j j') (hk : Rel b a k k') (e : u ≫ j'.left = v ≫ k'.left) :
      (u ≫ b.map) ≫ j.left = (v ≫ b.map) ≫ k.left := by
    rw [Category.assoc,Category.assoc,hj,hk,← Category.assoc,← Category.assoc,e]
  obtain ⟨w,hw,hw',hw''⟩ := h (x ≫ b.map) (y ≫ b.map) (z ≫ b.map) (H x y ht hs h₁)
    (H x z hs hs h₂) (H y z ht ht h₃)
  have he : w ≫ U₂.hom = (x ≫ D₁.hom) ≫ i := by
    rw [← MorphismProperty.Over.w l,← Category.assoc,hw,Category.assoc,b.eq,Category.assoc]
  have C : IsPullback c.map D₂.hom U₂.hom i := hc
  let v := C.lift w (x ≫ D₁.hom) he
  have hv : v ≫ c.map = w := C.lift_fst ..
  have H' (u : Z ⟶ D₁.left) {j : U₂ ⟶ U₁} {k : D₂ ⟶ D₁} (e : Rel c b j k)
      (hw : w ≫ j.left = u ≫ b.map) (hu : x ≫ D₁.hom = u ≫ D₁.hom) : v ≫ k.left = u := by
    apply IsPullback.hom_ext hb
    · rw [Category.assoc,← e,← Category.assoc,hv,hw]
    · rw [Category.assoc,MorphismProperty.Over.w,← hu]
      exact C.lift_snd ..
  refine ⟨v,H' x hl hw rfl,H' y hm hw' ?_,H' z hr hw'' ?_⟩
  · have hh := congrArg (· ≫ D.hom) h₁
    simpa only [Category.assoc,MorphismProperty.Over.w] using hh
  · have hh := congrArg (· ≫ D.hom) h₂
    simpa only [Category.assoc,MorphismProperty.Over.w] using hh

theorem Triangles.change (h : Triangles s t l m r) (i : Y ⟶ X) :
    Triangles (changeMap i s) (changeMap i t) (changeMap i l) (changeMap i m)
      (changeMap i r) :=
  h.pull (canonical_cart i U₁) (canonical_cart i U₂) (rel_canonical i s)
    (rel_canonical i t) (rel_canonical i l) (rel_canonical i m) (rel_canonical i r)

end
end ConjectureE.SheafLift.Spread
