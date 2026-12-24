import ConjectureE.ComparisonTheory.TestLink

/-! # Functoriality for étale tests and Cartesian squares -/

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

namespace Link

def Rel (a : Link i D U) (b : Link i D₁ U₁) (s : U ⟶ U₁) (t : D ⟶ D₁) : Prop :=
  a.map ≫ s.left = t.left ≫ b.map

variable {a : Link i D U} {b : Link i D₁ U₁} {c : Link i D₂ U₂}
    {s : U ⟶ U₁} {t : D ⟶ D₁} {l : U₁ ⟶ U₂} {m : D₁ ⟶ D₂}

theorem Rel.comp (e : Rel a b s t) (f : Rel b c l m) :
    Rel a c (s ≫ l) (t ≫ m) := by
  change a.map ≫ s.left ≫ l.left = (t.left ≫ m.left) ≫ c.map
  rw [← Category.assoc,e,Category.assoc,f,Category.assoc]

theorem Rel.cast (e : Rel a b s t) (hb : b.Cartesian) {t' : D ⟶ D₁}
    (e' : Rel a b s t') : t = t' := by
  apply MorphismProperty.Over.Hom.ext
  exact IsPullback.hom_ext hb (e.symm.trans e') ((MorphismProperty.Over.w t).trans
    (MorphismProperty.Over.w t').symm)

theorem Rel.cart (e : Rel a b s t) (ha : a.Cartesian) (hb : b.Cartesian) :
    IsPullback a.map t.left s.left b.map := by
  apply IsPullback.of_bot _ e hb
  rw [MorphismProperty.Over.w,MorphismProperty.Over.w]
  exact ha

theorem Rel.square (e : Rel a b s t) (n : ℕ) :
    (a.on n).Square (b.on n) s t := Link.square a b e n

theorem rel_canonical (i : Y ⟶ X) (s : U ⟶ U₁) :
    Rel (canonical i U) (canonical i U₁) s (changeMap i s) :=
  (etaleBaseChange_square i s).w

theorem Rel.chain {u : E ⟶ E₁} {a' : Link j E D} {b' : Link j E₁ D₁}
    (e : Rel a b s t) (e' : Rel a' b' t u) {r : T ⟶ X} (w : j ≫ i = r) :
    Rel (Link.chain a a' w) (Link.chain b b' w) s u := by
  change (a'.map ≫ a.map) ≫ s.left = u.left ≫ b'.map ≫ b.map
  rw [Category.assoc,e,← Category.assoc,e',Category.assoc]

theorem exists_rel (a : Link i D U) (hb : b.Cartesian) (s : U ⟶ U₁) :
    ∃ t, Rel a b s t := by
  have H : a.map ≫ s.left ≫ U₁.hom = D.hom ≫ i := by
    rw [MorphismProperty.Over.w,a.eq]
  have C : IsPullback b.map D₁.hom U₁.hom i := hb
  let z := C.lift (a.map ≫ s.left) D.hom ((Category.assoc ..).trans H)
  exact ⟨MorphismProperty.Over.homMk z (C.lift_snd ..),(C.lift_fst ..).symm⟩

end Link

end
end ConjectureE.SheafLift.Spread
