import ConjectureE.ComparisonTheory.SurvivingFibre
import ConjectureE.ComparisonTheory.TwoLoci

/-! # Spreading an étale cover of a geometric generic affine curve -/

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

theorem extend_chart {d : Y ⟶ T} {η : space Ω ⟶ T} {p : W ⟶ space Ω}
    {k : W ⟶ Y} {G : Stage η} {u : V ⟶ pullback d G.down} {l : W ⟶ V}
    (h : IsPullback l p (u ≫ pullback.snd d G.down) G.pt)
    (hk : l ≫ u ≫ pullback.fst d G.down = k)
    {e : U ⟶ V} [IsOpenImmersion e] [Etale (e ≫ u)]
    {s : G.base ⟶ space ℚ} {f : U ⟶ G.base} [Smooth (f ≫ G.down)]
    (hf : e ≫ u ≫ pullback.snd d G.down = f) (C : Chart s f) :
    Nonempty (Extension d η k p) := by
  have he : (C.l ≫ e) ≫ u ≫ pullback.snd d G.down = C.g ≫ C.i := by
    rw [Category.assoc,hf];exact C.eq
  haveI := line_smooth C.curve
  obtain ⟨c,hc,D,hD,a,b,j,cart,hj,hj',hj''⟩ := survivor h _ _ _ he
  let v := C.l ≫ e ≫ u
  have hv : v ≫ pullback.snd d G.down = C.g ≫ C.i := by
    simpa only [v,Category.assoc] using he
  haveI : Etale v := inferInstanceAs (Etale (C.l ≫ e ≫ u))
  haveI : Smooth (C.g ≫ C.i ≫ G.down) := by
    rw [← Category.assoc,← C.eq,Category.assoc]
    infer_instance
  refine ⟨{ G := G, R := C.T, i := C.i, V := C.Y, g := C.g, v := v, eq := hv,
            q := C.i ≫ s, chart := C.curve, c := c, hc := hc, D := D, a := a, b := b,
            j := j, cart := cart, fst := ?_, snd := hj'' }⟩
  rw [← hk,← Category.assoc j,hj']
  simp only [v,Category.assoc]

theorem extend_cover [IsAffine T] [IsAffine Y] [IsIntegral T] [IsAffine W]
    {η : space Ω ⟶ T} [IsDominant η] {s : T ⟶ space ℚ} [LocallyOfFiniteType s]
    {r : D ⟶ T} {v : D ⟶ space (Polynomial ℚ)} (hr : IsPullback r v s (line ℚ))
    {b : Y ⟶ D} [LocallyOfFiniteType b] {a : L ⟶ Z} [Etale a] {j : L ⟶ Y}
    {i : Z ⟶ D} {p : Z ⟶ space Ω} (hi : IsPullback i p r η) (hj : IsPullback j a b i)
    (w : W ⟶ L) [Etale w] [Nonempty W] :
    Nonempty (Extension (b ≫ r) η (w ≫ j) (w ≫ a ≫ p)) := by
  haveI : IsAffine D := .of_isPullback hr
  haveI := line_ft hr
  have H := hj.paste_vert hi
  obtain ⟨G,V,hV,l,u,hu,h⟩ := affine_model H w
  obtain ⟨m,hm,U,hU,hu',e,he,het,ht,hs⟩ := two_loci G s hi hj h
  haveI := LocallyOfFiniteType.isLocallyNoetherian s
  haveI := LocallyOfFiniteType.isLocallyNoetherian G.down
  have hA := (IsPullback.of_hasPullback r G.down).flip.paste_vert hr
  obtain ⟨C⟩ := good_chart hA (e ≫ u ≫ m)
  have H₁ := h.paste_vert (liftPoint_cart H G)
  have heq : l ≫ u ≫ pullback.fst (b ≫ r) G.down = w ≫ j := by
    rw [← Category.assoc,h.w,Category.assoc,liftPoint_fst]
  haveI : Smooth (((e ≫ u ≫ m) ≫ pullback.snd r G.down) ≫ G.down) := by
    rw [Category.assoc];exact hs
  apply extend_chart H₁ heq (e := e) _ C
  rw [Category.assoc,Category.assoc,hm]

end
end ConjectureE.ComparisonTheory.Curves
