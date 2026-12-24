import ConjectureE.ComparisonTheory.TriangleChart

/-! # Realizing matching Kummer cocycles on the base and the fibre -/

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

local notation "μ" => KummerSequence.rootsOfUnity
variable {U U₁ U₂ U₃ : X.Etale} {D D₁ D₂ D₃ : Y.Etale}
    {E E₁ E₂ E₃ : T.Etale} {j : T ⟶ Y} {n : ℕ}

open Link
variable {a : Link i D U} {b : Link i D₁ U₁}
    {s t : U₁ ⟶ U} {f g : D₁ ⟶ D}

theorem realize [Surjective U.hom] [Surjective (pair s t).left]
    [Surjective D.hom] [Surjective (pair f g).left] (hs : Rel b a s f) (ht : Rel b a t g)
    (z : global (two (μ Y n))) (y : Sec (one (μ Y n)) D)
    (hy : atTest (last (μ Y n)) _ y = onTest z D)
    (v : Sec (mid (μ Y n)) D₁)
    (hv : atTest (step (μ Y n)) _ v = res _ f y - res _ g y)
    (w : Sec (mid (μ X n)) U₁)
    (hl : Edges.Cocycle s t (atTest (step (μ X n)) _ w))
    (hh : Edges.Cocycle f g ((b.on n).zero w - v)) :
    ∃ x : Sheaf.H.{0} (μ X n) 2, rootsPullback i n 2 x = cohom (μ Y n) z := by
  let el := (Brauer.terminalTest X).hom_ext (s ≫ toTop U) (t ≫ toTop U)
  let eh := (Brauer.terminalTest Y).hom_ext (f ≫ toTop D) (g ≫ toTop D)
  haveI : Surjective (toTop U).left := inferInstanceAs (Surjective U.hom)
  haveI : Surjective (Edges.side (toTop U) s t el).left :=
    inferInstanceAs (Surjective (pair s t).left)
  haveI : Surjective (toTop D).left := inferInstanceAs (Surjective D.hom)
  haveI : Surjective (Edges.side (toTop D) f g eh).left :=
    inferInstanceAs (Surjective (pair f g).left)
  obtain ⟨u,hu⟩ := Edges.solve_cover el _ hl
  obtain ⟨x,hx⟩ := Edges.glue el (atTest (last (μ X n)) _ u) (by
    rw [← natural,← natural,← sub_eq_zero,← map_sub,hu,last_zero])
  obtain ⟨r,hr⟩ := Edges.solve_cover eh _ hh

  let d := (a.on n).first u - y - atTest (step (μ Y n)) _ r
  have he : res _ f d = res _ g d := by
    have H := congrArg (b.on n).first hu
    rw [map_sub,(hs.square n).first,(ht.square n).first,(b.on n).step_comm] at H
    have H' := congrArg (atTest (step (μ Y n)) _) hr
    rw [map_sub,map_sub,natural,natural,hv] at H'
    dsimp only [d]
    rw [map_sub,map_sub,map_sub,map_sub,← sub_eq_zero,sub_sub_sub_comm,sub_sub_sub_comm
      (res _ f ((a.on n).first u)) (res _ f y),H,H',sub_self]
  obtain ⟨v,hv⟩ := Edges.glue eh d he
  refine ⟨cohom _ x,?_⟩
  rw [← roots_cohom,cohom_eq]
  refine ⟨v,?_⟩
  apply res_injective _ (toTop D)
  change res _ (toTop D) (atTest (last (μ Y n)) _ v) =
    res _ (toTop D) ((rootsGlobal n i).second x - z)
  rw [map_sub,← (a.terminal n).second,← natural,hv]
  dsimp only [d]
  rw [map_sub,last_zero,sub_zero,map_sub,hy,hx,(a.on n).last_comm]

end
end ConjectureE.SheafLift.Spread
