import ConjectureE.SheafLift.GeometricCoboundary

/-! # A single affine chart parametrizing triangles of an étale hypercover -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {U W V Y : X.Etale} {A : Ab X}

namespace Edges

def Spans (a b : W ⟶ U) (l m r : V ⟶ W) : Prop :=
  ∀ ⦃R : X.Etale⦄ (f g k : R ⟶ W), f ≫ b = g ≫ a → f ≫ a = k ≫ a → g ≫ b = k ≫ b →
    ∃ t : R ⟶ V, t ≫ l = f ∧ t ≫ m = g ∧ t ≫ r = k

theorem Spans.cocycle {a b : W ⟶ U} {l m r : V ⟶ W} (s : Spans a b l m r)
    (d : Sec A W) (h : res _ l d + res _ m d = res _ r d) : Cocycle a b d := by
  intro R f g k h₁ h₂ h₃
  obtain ⟨t,rfl,rfl,rfl⟩ := s f g k h₁ h₂ h₃
  simpa only [map_add,res_comp] using congrArg (res A t) h

end Edges

variable {k : Type} [Field k] {p : X ⟶ space k} {E F : Level k}
    {C D H : ChartAt p E}

namespace ChartAt
variable (a b : Arrow D C)

def endpoint : Arrow (product b a) C.pairs :=
  pair ((left b a).comp a) ((right b a).comp b)

abbrev triangles := product (endpoint a b) (pair a b)

abbrev leg₁ : Arrow (triangles a b) D := (left (endpoint a b) (pair a b)).comp (left b a)
abbrev leg₂ : Arrow (triangles a b) D := (left (endpoint a b) (pair a b)).comp (right b a)
abbrev leg₃ : Arrow (triangles a b) D := right (endpoint a b) (pair a b)

theorem triangles_affine [IsSeparated p] [IsAffine C.T.left] [IsAffine D.T.left] :
    IsAffine (triangles a b).T.left := by
  haveI := product_of_affines b a
  exact product_of_affines _ _

theorem triangles_high :
    (leg₁ a b).high ≫ b.high = (leg₂ a b).high ≫ a.high ∧
    (leg₁ a b).high ≫ a.high = (leg₃ a b).high ≫ a.high ∧
    (leg₂ a b).high ≫ b.high = (leg₃ a b).high ≫ b.high := by
  let l := left (endpoint a b) (pair a b)
  let r := leg₃ a b
  have h : l.high ≫ (endpoint a b).high = r.high ≫ (pair a b).high := product_high _ _
  refine ⟨?_,?_,?_⟩
  · exact (Category.assoc ..).trans ((congrArg (l.high ≫ ·) (product_high b a)).trans
      (Category.assoc ..).symm)
  · have H := congrArg (· ≫ C.first.high) h
    dsimp only at H
    have e : (endpoint a b).high ≫ C.first.high = (left b a).high ≫ a.high := pair_high_left ..
    rw [Category.assoc,Category.assoc,e,pair_high_left] at H
    exact (Category.assoc ..).trans H
  · have H := congrArg (· ≫ C.second.high) h
    dsimp only at H
    have e : (endpoint a b).high ≫ C.second.high = (right b a).high ≫ b.high := pair_high_right ..
    rw [Category.assoc,Category.assoc,e,pair_high_right] at H
    exact (Category.assoc ..).trans H

theorem triangles_span :
    Edges.Spans a.low b.low (leg₁ a b).low (leg₂ a b).low (leg₃ a b).low := by
  intro R f g t h₁ h₂ h₃
  let u : R ⟶ (product b a).T := pullback.lift f g h₁
  have hu : u ≫ (left b a).low = f := pullback.lift_fst ..
  have hu' : u ≫ (right b a).low = g := pullback.lift_snd ..
  have h : u ≫ (endpoint a b).low = t ≫ (pair a b).low := by
    apply pair_ext
    · rw [Category.assoc,Category.assoc,endpoint,pair_left,pair_left]
      exact (Category.assoc ..).symm.trans (by rw [hu,h₂])
    · rw [Category.assoc,Category.assoc,endpoint,pair_right,pair_right]
      exact (Category.assoc ..).symm.trans (by rw [hu',h₃])
  let s := pullback.lift u t h
  have hs : s ≫ (left (endpoint a b) (pair a b)).low = u := pullback.lift_fst ..
  exact ⟨s,(Category.assoc ..).symm.trans ((congrArg (· ≫ (left b a).low) hs).trans hu),
    (Category.assoc ..).symm.trans ((congrArg (· ≫ (right b a).low) hs).trans hu'),
    pullback.lift_snd ..⟩

theorem pair_high_ext {V : (geometricSpace p).Etale} {l m : V ⟶ C.pairs.V}
    (h : l ≫ C.first.high = m ≫ C.first.high) (h' : l ≫ C.second.high = m ≫ C.second.high) : l = m :=
  pullback.hom_ext h h'

theorem triangles_span_high :
    Edges.Spans a.high b.high (leg₁ a b).high (leg₂ a b).high (leg₃ a b).high := by
  intro R f g t h₁ h₂ h₃
  let u : R ⟶ (product b a).V := pullback.lift f g h₁
  have hu : u ≫ (left b a).high = f := pullback.lift_fst ..
  have hu' : u ≫ (right b a).high = g := pullback.lift_snd ..
  have h : u ≫ (endpoint a b).high = t ≫ (pair a b).high := by
    apply pair_high_ext
    · rw [Category.assoc,Category.assoc,endpoint,pair_high_left,pair_high_left]
      exact (Category.assoc ..).symm.trans (by rw [hu,h₂])
    · rw [Category.assoc,Category.assoc,endpoint,pair_high_right,pair_high_right]
      exact (Category.assoc ..).symm.trans (by rw [hu',h₃])
  let s := pullback.lift u t h
  have hs : s ≫ (left (endpoint a b) (pair a b)).high = u := pullback.lift_fst ..
  exact ⟨s,(Category.assoc ..).symm.trans ((congrArg (· ≫ (left b a).high) hs).trans hu),
    (Category.assoc ..).symm.trans ((congrArg (· ≫ (right b a).high) hs).trans hu'),
    pullback.lift_snd ..⟩

theorem compare_back (h : E ≤ F) {R : X.Etale} (f g : R ⟶ (D.up h).T)
    (e : f ≫ (a.up h).low = g ≫ (b.up h).low) :
    (f ≫ D.back h) ≫ a.low = (g ≫ D.back h) ≫ b.low := by
  rw [Category.assoc,Category.assoc,← a.up_back,← b.up_back,← Category.assoc,e,Category.assoc]

theorem compare_proj (h : E ≤ F) {R : X.Etale} (f g : R ⟶ (D.up h).T)
    (e : f ≫ (a.up h).low = g ≫ (b.up h).low) :
    f ≫ (D.up h).proj = g ≫ (D.up h).proj := by
  have H := congrArg (fun m => m ≫ (C.up h).proj) e
  simpa only [Category.assoc,(a.up h).level,(b.up h).level] using H

theorem up_ext (h : E ≤ F) {R : X.Etale} {f g : R ⟶ (D.up h).T}
    (e : f ≫ D.back h = g ≫ D.back h) (e' : f ≫ (D.up h).proj = g ≫ (D.up h).proj) :
    f = g := by
  rw [up_proj] at e'
  exact pullback.hom_ext e e'

theorem spans_up (l m r : Arrow H D) (s : Edges.Spans a.low b.low l.low m.low r.low) (h : E ≤ F) :
    Edges.Spans (a.up h).low (b.up h).low (l.up h).low (m.up h).low (r.up h).low := by
  intro R f g t h₁ h₂ h₃
  obtain ⟨j,hj,hj',hj''⟩ := s (f ≫ D.back h) (g ≫ D.back h) (t ≫ D.back h)
    (compare_back b a h f g h₁) (compare_back a a h f t h₂) (compare_back b b h g t h₃)
  have he : j ≫ H.proj = (f ≫ (D.up h).proj) ≫ down p h := by
    rw [← l.level,← Category.assoc,hj,Category.assoc,D.back_level,Category.assoc]
  let u : R ⟶ (H.up h).T := pullback.lift j (f ≫ (D.up h).proj) he
  have hu : u ≫ H.back h = j := pullback.lift_fst ..
  have hu' : u ≫ (H.up h).proj = f ≫ (D.up h).proj := by rw [up_proj]; exact pullback.lift_snd ..
  refine ⟨u,up_ext h ?_ ?_,up_ext h ?_ ?_,up_ext h ?_ ?_⟩
  · rw [Category.assoc,l.up_back,← Category.assoc,hu,hj]
  · rw [Category.assoc,(l.up h).level,hu']
  · rw [Category.assoc,m.up_back,← Category.assoc,hu,hj']
  · rw [Category.assoc,(m.up h).level,hu',compare_proj b a h f g h₁]
  · rw [Category.assoc,r.up_back,← Category.assoc,hu,hj'']
  · rw [Category.assoc,(r.up h).level,hu',compare_proj a a h f t h₂]

end ChartAt

end
end ConjectureE.SheafLift
