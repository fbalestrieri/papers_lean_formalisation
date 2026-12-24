import ConjectureE.SheafLift.TriangleCharts
import ConjectureE.SheafLift.TriangleMatching

/-! # Transfer and splitting of geometric two-cocycles on étale hypercovers -/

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

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} {E F : Level k}
    {C D H : ChartAt p E} {n : ℕ}

namespace ChartAt
variable (a b : Arrow D C) (l m r : Arrow H D)

theorem matched (s : Edges.Spans a.low b.low l.low m.low r.low)
    (t : Edges.Spans a.high b.high l.high m.high r.high)
    (v : Sec (mid (mu _ n)) D.V)
    (x : Sec (mu X n) H.T) (hx : res _ l.high v + res _ m.high v - res _ r.high v =
      atTest (Injective.ι (mu _ n)) _ ((H.map n).coeff x)) :
    ∃ w : Sec (mid (mu X n)) D.T,
      Edges.Cocycle a.low b.low (atTest (step (mu X n)) _ w) ∧
      Edges.Cocycle a.high b.high ((D.map n).zero w - v) := by
  obtain ⟨w,hw⟩ := match_triangles D v
  have he := hw l m r x hx
  refine ⟨w,s.cocycle _ ?_,t.cocycle _ ?_⟩
  · have H := congrArg (atTest (step (mu X n)) _) he
    rw [map_sub,map_add,step_zero,natural,natural,natural] at H
    exact sub_eq_zero.mp H
  · have H' := congrArg (H.map n).zero he
    rw [map_sub,map_add,(H.map n).inc,(l.square n).zero,(m.square n).zero,(r.square n).zero] at H'
    rw [map_sub,map_sub,map_sub,← sub_eq_zero,sub_add_sub_comm,sub_sub_sub_comm,H',hx,sub_self]

theorem descend_triangles [CharZero k] [IsSeparated p] [IsAffine C.T.left] [IsAffine D.T.left]
    (hn : 0 < n) (y : Sec (one (mu _ n)) C.V) (v : Sec (mid (mu _ n)) D.V)
    (hv : atTest (step (mu _ n)) _ v = res _ a.high y - res _ b.high y) :
    ∃ (F : Level k) (h : E ≤ F) (w : Sec (mid (mu X n)) (D.up h).T),
      Edges.Cocycle (a.up h).low (b.up h).low (atTest (step (mu X n)) _ w) ∧
      Edges.Cocycle a.high b.high ((show Sec (mid (mu _ n)) D.V from ((D.up h).map n).zero w) - v) := by
  let T := triangles a b
  let d := res _ (leg₁ a b).high v + res _ (leg₂ a b).high v - res _ (leg₃ a b).high v
  have hd : atTest (step (mu _ n)) T.V d = 0 := by
    obtain ⟨e,f,g⟩ := triangles_high a b
    dsimp only [T,d]
    rw [map_sub,map_add,natural,natural,natural,hv]
    exact sub_eq_zero.mpr (Edges.differential _ _ y _ _ _ e f g)
  obtain ⟨x,hx⟩ := step_exact _ d hd
  haveI : IsAffine T.T.left := triangles_affine a b
  obtain ⟨F,u,z,hz⟩ := T.finite_root hn x
  have he : d = atTest (Injective.ι (mu _ n)) (T.up u).V (((T.up u).map n).coeff z) :=
    hx.symm.trans (congrArg (atTest (Injective.ι (mu _ n)) T.V) hz.symm)
  exact ⟨F,u,matched (a.up u) (b.up u) ((leg₁ a b).up u) ((leg₂ a b).up u)
    ((leg₃ a b).up u) (spans_up a b _ _ _ (triangles_span a b) u) (triangles_span_high a b) v z he⟩

theorem glue_two [Surjective (pair a b).high.left] [Surjective C.V.hom]
    (y : Sec (one (mu X n)) C.T) (w : Sec (mid (mu X n)) D.T)
    (hy : res _ a.low y - res _ b.low y = atTest (step (mu X n)) _ w) :
    ∃ x : atLevel p (two (mu X n)) E, res _ C.proj x = atTest (last (mu X n)) _ y := by
  haveI := C.proj_of_surj
  haveI : Surjective (Edges.side C.proj a.low b.low (a.level.trans b.level.symm)).left :=
    (pair a b).surj
  apply Edges.glue (a.level.trans b.level.symm)
  rw [← natural,← natural,← sub_eq_zero,← map_sub,hy,last_zero]

theorem realize [Surjective (pair a b).high.left] [Surjective C.V.hom]
    (z : global (two (mu (geometricSpace p) n))) (y : Sec (one (mu _ n)) C.V)
    (hy : atTest (last (mu _ n)) _ y = res _ C.terminal.high z)
    (v : Sec (mid (mu _ n)) D.V)
    (hv : atTest (step (mu _ n)) _ v = res _ a.high y - res _ b.high y)
    (w : Sec (mid (mu X n)) D.T)
    (hl : Edges.Cocycle a.low b.low (atTest (step (mu X n)) _ w))
    (hh : Edges.Cocycle a.high b.high ((D.map n).zero w - v)) :
    ∃ x : atLevel p (two (mu X n)) E, geoClass p n E x = cohom (mu _ n) z := by
  have el := a.level.trans b.level.symm
  have eh := (terminal_comp a).trans (terminal_comp b).symm
  haveI : Surjective (Edges.side C.proj a.low b.low el).left := (pair a b).surj
  haveI : Surjective (Edges.side C.terminal.high a.high b.high eh).left :=
    inferInstanceAs (Surjective (pair a b).high.left)
  haveI : Surjective C.terminal.high.left := inferInstanceAs (Surjective C.V.hom)
  obtain ⟨u,hu⟩ := Edges.solve_cover el _ hl
  obtain ⟨x,hx⟩ := glue_two a b u w hu
  obtain ⟨s,hs⟩ := Edges.solve_cover eh _ hh
  let d := (C.map n).first u - y - atTest (step (mu _ n)) _ s
  have he : res _ a.high d = res _ b.high d := by
    have H := congrArg (D.map n).first hu
    rw [map_sub,(a.square n).first,(b.square n).first,(D.map n).step_comm] at H
    have H' := congrArg (atTest (step (mu _ n)) _) hs
    rw [map_sub,map_sub,natural,natural,hv] at H'
    dsimp only [d]
    rw [map_sub,map_sub,map_sub,map_sub,← sub_eq_zero,sub_sub_sub_comm,sub_sub_sub_comm
      (res _ a.high ((C.map n).first u)) (res _ a.high y),H,H',sub_self]
  obtain ⟨t,ht⟩ := Edges.glue eh d he
  refine ⟨x,cohom_eq.mpr ⟨t,?_⟩⟩
  apply res_injective _ C.terminal.high
  change res _ C.terminal.high (atTest (last (mu _ n)) _ t) =
    res _ C.terminal.high (((base p E).map n).second x - (show Sec (two (mu _ n)) (base p E).V from z))
  rw [map_sub,← (C.terminal.square n).second,← natural,ht]
  have hr : res _ C.terminal.low x = atTest (last (mu X n)) _ u := hx
  dsimp only [d]
  rw [map_sub,last_zero,sub_zero,map_sub,hy,hr,(C.map n).last_comm]

end ChartAt

end
end ConjectureE.SheafLift
