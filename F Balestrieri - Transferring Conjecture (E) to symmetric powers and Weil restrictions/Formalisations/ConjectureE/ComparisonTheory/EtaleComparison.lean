import ConjectureE.ComparisonTheory.ExtendCover

/-! # Étale comparison after two changes of base -/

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

theorem compare_change {d : Y ⟶ T} {a : S ⟶ T} {i : B ⟶ T}
    {u : D ⟶ Y} {π : D ⟶ S} {l : X ⟶ Y} {f : X ⟶ B}
    (H : IsPullback l f d i) (K : IsPullback u π d a)
    {v : V ⟶ D} [Etale v] {h : E ⟶ B} [Etale h] {β : E ⟶ S}
    (e : β ≫ a = h ≫ i)
    {z : Z ⟶ V} {q : Z ⟶ E} (A : IsPullback z q (v ≫ π) β) :
    ∃ g : Z ⟶ X, Etale g ∧ g ≫ f = q ≫ h ∧ g ≫ l = z ≫ v ≫ u := by
  let R := IsPullback.of_hasPullback π β
  let L := IsPullback.of_hasPullback f h
  have P := R.paste_horiz K
  rw [e] at P
  let W := L.paste_horiz H
  let ε := P.isoIsPullback _ _ W
  obtain ⟨m,hm,hm'⟩ := upper_square R A
  haveI : Etale m := MorphismProperty.of_isPullback hm inferInstance
  have h₁ : ε.hom ≫ pullback.snd f h = pullback.snd π β := P.isoIsPullback_hom_snd ..
  have h₂ : ε.hom ≫ pullback.fst f h ≫ l = pullback.fst π β ≫ u :=
    P.isoIsPullback_hom_fst ..
  refine ⟨m ≫ ε.hom ≫ pullback.fst f h,inferInstance,?_,?_⟩
  · rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc ε.hom,h₁,
      ← Category.assoc,hm']
  · rw [Category.assoc,Category.assoc,h₂,← Category.assoc,← hm.w,Category.assoc]

theorem extend_square {g : V ⟶ B} {m : E ⟶ B} {z : Z ⟶ V} {q : Z ⟶ E}
    (A : IsPullback z q g m) (i : B ⟶ S) [Mono i] :
    IsPullback z q (g ≫ i) (m ≫ i) := by
  have H : IsPullback m (𝟙 E) i (m ≫ i) :=
    .of_vert_isIso_mono ⟨by rw [Category.id_comp]⟩
  simpa only [Category.comp_id] using A.paste_vert H

variable {d : Y ⟶ T} {η : space Ω ⟶ T} {u : W ⟶ Y} {b : W ⟶ space Ω}

theorem Extension.compare (L : Extension d η u b)
    {i : B ⟶ T} {l : X ⟶ Y} {f : X ⟶ B} (H : IsPullback l f d i)
    {h : E ⟶ B} [Etale h] {m : E ⟶ L.R} (e : m ≫ L.i ≫ L.G.down = h ≫ i)
    {z : Z ⟶ L.V} {q : Z ⟶ E} (A : IsPullback z q L.g m) :
    ∃ g : Z ⟶ X, Etale g ∧ g ≫ f = q ≫ h ∧ g ≫ l = z ≫ L.v ≫ pullback.fst d L.G.down := by
  have hh := extend_square A L.i
  rw [← L.eq] at hh
  exact compare_change H (.of_hasPullback ..) ((Category.assoc ..).trans e) hh

end
end ConjectureE.ComparisonTheory.Curves
