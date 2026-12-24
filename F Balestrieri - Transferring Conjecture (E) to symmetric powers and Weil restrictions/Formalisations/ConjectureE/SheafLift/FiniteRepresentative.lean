import ConjectureE.SheafLift.TriangleDescent
import ConjectureE.SheafLift.FiniteLevelDescent

/-! # Continuity of geometric degree-two cohomology and Kummer descent -/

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

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ space k} {E F : Level k}
    {C D : ChartAt p E} {n : ℕ}

namespace ChartAt
variable [CharZero k] [IsSeparated p]

theorem realize_after [IsAffine C.T.left] [IsAffine D.T.left]
    (a b : Arrow D C) [Surjective (pair a b).high.left] [Surjective C.V.hom]
    (hn : 0 < n) (z : global (two (mu (geometricSpace p) n))) (y : Sec (one (mu _ n)) C.V)
    (hy : atTest (last (mu _ n)) _ y = res _ C.terminal.high z)
    (v : Sec (mid (mu _ n)) D.V)
    (hv : atTest (step (mu _ n)) _ v = res _ a.high y - res _ b.high y) :
    ∃ (F : Level k) (x : atLevel p (two (mu X n)) F), geoClass p n F x = cohom (mu _ n) z := by
  obtain ⟨F,u,w,hl,hh⟩ := descend_triangles a b hn y v hv
  haveI : Surjective (pair (a.up u) (b.up u)).high.left :=
    inferInstanceAs (Surjective (pair a b).high.left)
  haveI : Surjective (C.up u).V.hom := inferInstanceAs (Surjective C.V.hom)
  exact ⟨F,realize (a.up u) (b.up u) z y hy v hv w hl hh⟩

omit [CharZero k] [IsSeparated p] in
theorem cover_pairs {D : ChartAt p F} (h : E ≤ F) (e : Arrow D (C.pairs.up h)) :
    (pair (e.comp (C.first.up h)) (e.comp (C.second.up h))).high = e.high := by
  apply pair_high_ext (C := C)
  · exact pair_high_left (e.comp (C.first.up h)) (e.comp (C.second.up h))
  · exact pair_high_right (e.comp (C.first.up h)) (e.comp (C.second.up h))

theorem represent [IsAffine C.T.left] [Surjective C.V.hom] [LocallyOfFiniteType p]
    (hn : 0 < n) (z : global (two (mu (geometricSpace p) n))) (y : Sec (one (mu _ n)) C.V)
    (hy : atTest (last (mu _ n)) _ y = res _ C.terminal.high z) :
    ∃ (F : Level k) (x : atLevel p (two (mu X n)) F), geoClass p n F x = cohom (mu _ n) z := by
  let d := res _ C.first.high y - res _ C.second.high y
  have hd : atTest (last (mu _ n)) C.pairs.V d = 0 := by
    dsimp only [d]
    rw [map_sub,natural,natural,hy,res_comp,res_comp,terminal_comp,terminal_comp,sub_self]
  obtain ⟨F,u,D,hD,e,he,v,hv⟩ := C.pairs.cover_step d hd
  let a := e.comp (C.first.up u)
  let b := e.comp (C.second.up u)
  haveI : Surjective (pair a b).high.left := by rw [cover_pairs]; exact he
  haveI : Surjective (C.up u).V.hom := inferInstanceAs (Surjective C.V.hom)
  apply realize_after a b hn z y hy v
  refine hv.trans ?_
  dsimp only [d]
  rw [map_sub]
  exact congrArg₂ (· - ·) (res_comp _ e.high (C.first.up u).high y)
    (res_comp _ e.high (C.second.up u).high y)

theorem finite_representative [QuasiCompact p] [LocallyOfFiniteType p] (hn : 0 < n) :
    FiniteRepresentative p n := by
  intro c
  obtain ⟨z,rfl⟩ := cohom_surjective (mu (geometricSpace p) n) c
  let E : Level k := ⊥
  let B := base p E
  haveI : CompactSpace B.T.left := compact_base p E
  obtain ⟨F,u,C,hC,a,ha,y,hy⟩ := B.cover (last (mu (geometricSpace p) n)) z
  have H : a.high = C.terminal.high := (Brauer.terminalTest _).hom_ext _ _
  haveI : Surjective C.V.hom := by rw [H] at ha; exact ha
  exact represent (C := C) hn z y (hy.trans (congrArg (fun m => res (two (mu _ n)) m z) H))

end ChartAt

/-- Descent of degree-two Kummer classes along a morphism with vanishing
first geometric Kummer groups on both schemes. -/
theorem geometric_descent [CharZero k] (i : Y ⟶ X)
    [Smooth p] [IsProper p] [GeometricallyIntegral p]
    [Smooth (i ≫ p)] [IsProper (i ≫ p)] [GeometricallyIntegral (i ≫ p)] (hn : 0 < n)
    (hx : Subsingleton (Sheaf.H.{0} (rootsOfUnity (geometricSpace p) n) 1))
    (hy : Subsingleton (Sheaf.H.{0} (rootsOfUnity (geometricSpace (i ≫ p)) n) 1))
    (v : Sheaf.H.{0} (rootsOfUnity Y n) 2)
    (c : invariantH2 p n) (hv : geometricPullback p i n c.val = geomRestriction (i ≫ p) n v) :
    v ∈ (rootsPullback i n 2).range :=
  finite_level_descent p n i (member_coeff n p i) (ChartAt.finite_representative hn)
    (ChartAt.finite_equality hn) (ChartAt.finite_equality hn)
    (ChartAt.first_dies hn hx) (ChartAt.first_dies hn hy) v c hv

end
end ConjectureE.SheafLift
