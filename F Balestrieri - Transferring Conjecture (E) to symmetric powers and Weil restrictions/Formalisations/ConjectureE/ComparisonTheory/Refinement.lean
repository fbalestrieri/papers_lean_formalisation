import ConjectureE.ComparisonTheory.EtaleComparison
import ConjectureE.ComparisonTheory.PointedNeighbourhood

/-! # Matching the chosen fibre in the lifted family -/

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

variable {d : Y ⟶ T} {i : B ⟶ T} {p : B ⟶ space ℂ} {y : space ℂ ⟶ B}
    {l : X ⟶ Y} {f : X ⟶ B} {r : F ⟶ X} {b : F ⟶ space ℂ} {w : W ⟶ F}

theorem Extension.fibre (L : Extension d (y ≫ i) (w ≫ r ≫ l) (w ≫ b))
    (H : IsPullback l f d i) (J : IsPullback r b f y)
    {h : E ⟶ B} {c : space ℂ ⟶ E} (hc : c ≫ h = y)
    {m : E ⟶ L.R} (hm : c ≫ m = L.c)
    {z : Z ⟶ L.V} {q : Z ⟶ E} (A : IsPullback z q L.g m)
    {g : Z ⟶ X} (hg : g ≫ f = q ≫ h)
    (hg' : g ≫ l = z ≫ L.v ≫ pullback.fst d L.G.down) :
    ∃ a : L.D ⟶ Z, IsPullback a L.b q c ∧ (L.j ≫ w) ≫ r = a ≫ g := by
  have P : IsPullback L.a L.b L.g (c ≫ m) := by rw [hm];exact L.cart
  obtain ⟨a,ha,ha'⟩ := split_square A P
  refine ⟨a,ha,H.hom_ext ?_ ?_⟩
  · rw [Category.assoc,Category.assoc,Category.assoc,hg',← Category.assoc a,ha',L.fst]
  · have he : (L.j ≫ w) ≫ b = L.b := by rw [Category.assoc,L.snd]
    rw [Category.assoc a,hg,← Category.assoc a,ha.w,Category.assoc L.b,hc,
      Category.assoc (L.j ≫ w)]
    exact (congrArg (fun m => (L.j ≫ w) ≫ m) J.w).trans
      ((Category.assoc ..).symm.trans (congrArg (fun m => m ≫ y) he))

/-- Comparison diagram including a section, a specified geometric fibre
and an étale map of total spaces. -/
structure Refinement (p : B ⟶ space ℂ) (f : X ⟶ B) (y : space ℂ ⟶ B)
    (r : F ⟶ X) (b : F ⟶ space ℂ) (w : W ⟶ F) where
  E : Scheme.{0}
  [aff : IsAffine E]
  [integral : IsIntegral E]
  h : E ⟶ B
  [etale : Etale h]
  c : space ℂ ⟶ E
  hc : c ≫ h = y
  Z : Scheme.{0}
  q : Z ⟶ E
  chart : OpenLine (h ≫ p) q
  g : Z ⟶ X
  [cover : Etale g]
  eq : g ≫ f = q ≫ h
  s : E ⟶ Z
  section_eq : s ≫ q = 𝟙 E
  D : Scheme.{0}
  [nonempty : Nonempty D]
  j : D ⟶ W
  [restriction : IsOpenImmersion j]
  a : D ⟶ Z
  t : D ⟶ space ℂ
  fibre : IsPullback a t q c
  fst : (j ≫ w) ≫ r = a ≫ g
  snd : (j ≫ w) ≫ b = t

attribute [instance] Refinement.aff Refinement.integral Refinement.etale Refinement.cover
  Refinement.nonempty Refinement.restriction

theorem Extension.refinement [IsAffine B] [Smooth p]
    (L : Extension d (y ≫ i) (w ≫ r ≫ l) (w ≫ b))
    (hy : y ≫ p = 𝟙 _) (H : IsPullback l f d i) (J : IsPullback r b f y) :
    Nonempty (Refinement p f y r b w) := by
  obtain ⟨E,hE,hE',h,hh,x,c,hc,hc',hx⟩ := L.neighbourhood hy
  let m := x ≫ L.g
  let A := IsPullback.of_hasPullback L.g m
  have he : m ≫ L.q = (h ≫ p) ≫ spec (algebraMap ℚ ℂ) := unique_rational _ _
  obtain ⟨C⟩ := OpenLine.change L.chart he A
  obtain ⟨g,hg,hg',hg''⟩ := L.compare H hx A
  obtain ⟨a,ha,ha'⟩ := L.fibre H J hc hc' A hg' hg''
  let s := A.lift x (𝟙 _) (by rw [Category.id_comp])
  exact ⟨{ E := E, h := h, c := c, hc := hc, Z := pullback L.g m, q := pullback.snd _ _,
           chart := C, g := g, eq := hg', s := s, section_eq := A.lift_snd ..,
           D := L.D, j := L.j, a := a, t := L.b, fibre := ha, fst := ha',
           snd := (Category.assoc ..).trans L.snd }⟩

end
end ConjectureE.ComparisonTheory.Curves
