import ConjectureE.SheafLift.GeometricCoboundary

/-! # Equality in geometric H² is detected at a finite level -/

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
    {C D : ChartAt p E} {n : ℕ}

namespace ChartAt

theorem restrict_up {A : Ab X} (a : Arrow D C) (h : E ≤ F) (x : Sec A C.T) :
    res A (D.back h) (res A a.low x) = res A (a.up h).low (res A (C.back h) x) :=
  (res_comp ..).trans ((congrArg (fun m => res A m x) (a.up_back h).symm).trans
    (res_comp A (a.up h).low (C.back h) x).symm)

theorem restrict_proj {A : Ab X} (C : ChartAt p E) (h : E ≤ F) (x : atLevel p A E) :
    res A (C.back h) (res A C.proj x) = res A (C.up h).proj (res A (down p h) x) := by
  rw [res_comp,res_comp,C.back_level]
  rfl

theorem on_overlap [CharZero k] [IsSeparated p] [IsAffine C.T.left] [Surjective C.V.hom]
    (hn : 0 < n) (x : atLevel p (two (mu X n)) E)
    (u : Sec (one (mu X n)) C.T) (hu : atTest (last (mu X n)) _ u = res _ C.proj x)
    (b : global (one (mu (geometricSpace p) n))) (v : Sec (mid (mu _ n)) C.V)
    (hv : atTest (step (mu _ n)) _ v = (C.map n).first u - res _ C.terminal.high b) :
    ∃ (F : Level k) (h : E ≤ F), Lifts (mu X n) (res _ (down p h) x) := by
  let y := res _ C.first.low u - res _ C.second.low u
  have hy : atTest (last (mu X n)) _ y = 0 := by
    dsimp only [y]
    rw [map_sub,natural,natural,hu,res_comp,res_comp,C.first.level,C.second.level,sub_self]
  let w := res _ C.first.high v - res _ C.second.high v
  have hw : atTest (step (mu _ n)) _ w = (C.pairs.map n).first y := by
    dsimp only [w,y]
    rw [map_sub,natural,natural,hv,map_sub,map_sub,res_comp,res_comp,
      terminal_comp,terminal_comp,sub_sub_sub_cancel_right,map_sub,(C.first.square n).first,
      (C.second.square n).first]
  obtain ⟨F,h,z,hz,he⟩ := transfer (C := C.pairs) hn y hy w hw
  haveI : Surjective (pair (C.first.up h) (C.second.up h)).high.left := pair_surj C
  haveI : Surjective (C.up h).V.hom := inferInstanceAs (Surjective C.V.hom)
  refine ⟨F,h,match_edges (C.first.up h) (C.second.up h) _ (res _ (C.back h) u) ?_ v z ?_ he⟩
  · exact (natural (last (mu X n)) (C.back h) u).trans
      ((congrArg (res (two (mu X n)) (C.back h)) hu).trans (C.restrict_proj h x))
  · dsimp only [y] at hz
    rw [map_sub,restrict_up,restrict_up] at hz
    exact hz

theorem compare [CharZero k] [LocallyOfFiniteType p] [IsSeparated p]
    [IsAffine C.T.left] [Surjective C.V.hom]
    (hn : 0 < n) (x : atLevel p (two (mu X n)) E)
    (u : Sec (one (mu X n)) C.T) (hu : atTest (last (mu X n)) _ u = res _ C.proj x)
    (b : global (one (mu (geometricSpace p) n)))
    (hb : atTest (last (mu _ n)) (base p E).V b = ((base p E).map n).second x) :
    ∃ (F : Level k) (h : E ≤ F), Lifts (mu X n) (res _ (down p h) x) := by
  let y := (C.map n).first u - res _ C.terminal.high b
  have hy : atTest (last (mu _ n)) _ y = 0 := by
    dsimp only [y]
    rw [map_sub,← (C.map n).last_comm,hu,natural,hb]
    exact sub_eq_zero.mpr ((C.terminal.square n).second x)
  obtain ⟨F,h,R,hR,a,ha,v,hv⟩ := C.cover_step y hy
  haveI : Surjective R.V.hom := by
    rw [← MorphismProperty.Over.w a.high]
    exact inferInstanceAs (Surjective (a.high.left ≫ C.V.hom))
  let t : (C.up h).T ⟶ C.T := C.back h
  let w := res _ a.low (res _ t u)
  have hw : atTest (last (mu X n)) R.T w = res _ R.proj (res _ (down p h) x) := by
    dsimp only [w]
    rw [natural,natural,hu]
    have he : res _ t (res _ C.proj x) = res _ (C.up h).proj (res _ (down p h) x) :=
      C.restrict_proj h x
    rw [he,res_comp,a.level]
  have hw' : atTest (step (mu _ n)) _ v = (R.map n).first w - res _ R.terminal.high b := by
    have H : ((C.up h).map n).first (res _ t u) = (C.map n).first u :=
      ((C.up_square h n).first u).trans (res_id _ _)
    have hs : res _ a.high (res _ C.terminal.high b) = res _ R.terminal.high b :=
      (res_comp _ a.high (C.up h).terminal.high b).trans
        (congrArg (fun m => res (one (mu _ n)) m b) (terminal_comp a))
    dsimp only [w]
    rw [hv,map_sub,hs,(a.square n).first,H]
  obtain ⟨L,h',hl⟩ := on_overlap (C := R) hn _ w hw b v hw'
  rw [res_comp,down_comp] at hl
  exact ⟨L,h.trans h',hl⟩

theorem finite_equality [CharZero k] [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    (hn : 0 < n) : FiniteEquality p n := by
  intro E x y h
  haveI := compact_base p E
  let z := x - y
  have hv : Lifts (mu _ n) (((base p E).map n).second z) := by
    dsimp only [z]
    rw [map_sub]
    exact cohom_eq.mp h
  obtain ⟨b,hb⟩ := hv
  obtain ⟨T,l,u,hT,_,hl,hu⟩ := sheafEpi_singleAffineCover (last (mu X n)) z
  let D := above l
  haveI : IsAffine D.T.left := hT
  haveI : Surjective D.proj.left := by rw [above_proj]; exact hl
  haveI := D.surj_of_proj
  refine compare (C := D) hn z u ?_ b hb
  rw [above_proj]
  exact hu

end ChartAt

end
end ConjectureE.SheafLift
