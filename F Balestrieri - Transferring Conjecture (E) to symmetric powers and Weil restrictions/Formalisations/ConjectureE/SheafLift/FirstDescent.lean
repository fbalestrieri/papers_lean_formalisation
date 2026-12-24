import ConjectureE.SheafLift.ThroughField
import ConjectureE.SheafLift.PairMatching

/-! # Descending degree-one geometric Kummer classes to a finite extension -/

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

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} {E : Level k}
    {C D : ChartAt p E} {n : ℕ}

namespace ChartAt

def DescendsFirst (E : Level k) (z : global (nextObj (mu (geometricSpace p) n))) : Prop :=
  ∃ (F : Level k) (_ : E ≤ F) (x : global (nextObj (mu (scalarExtension F p) n)))
    (t : global (mid (mu (geometricSpace p) n))),
    atTest (SheafLift.proj _) _ t = globalNext n (toLevel p F) x - z

theorem match_first {L : Level k} (h : L ≤ E)
    (a b : Arrow D C) [Surjective (pair a b).high.left] [Surjective C.V.hom]
    (z : global (nextObj (mu (geometricSpace p) n))) (v : Sec (mid (mu _ n)) C.V)
    (hv : atTest (SheafLift.proj _) _ v = res _ C.terminal.high z)
    (x : Sec (mu X n) D.T)
    (hx : res _ a.high v - res _ b.high v =
      atTest (Injective.ι (mu _ n)) _ ((D.map n).coeff x)) : DescendsFirst L z := by
  obtain ⟨w,hw⟩ := match_pairs C v
  have H := hw a b x hx
  have el := a.level.trans b.level.symm
  have eh := (terminal_comp a).trans (terminal_comp b).symm
  haveI := C.proj_of_surj
  haveI : Surjective (Edges.side C.proj a.low b.low el).left := (pair a b).surj
  haveI : Surjective (Edges.side C.terminal.high a.high b.high eh).left :=
    inferInstanceAs (Surjective (pair a b).high.left)
  haveI : Surjective C.terminal.high.left := inferInstanceAs (Surjective C.V.hom)
  have eq : res _ a.low (atTest (SheafLift.proj _) _ w) =
      res _ b.low (atTest (SheafLift.proj _) _ w) := by
    rw [← natural,← natural,← sub_eq_zero,← map_sub,H,proj_zero]
  obtain ⟨y,hy⟩ := Edges.glue el _ eq
  let d := (C.throughField n).zero w - v
  have hd : res _ a.high d = res _ b.high d := by
    have H' := congrArg (D.throughField n).zero H
    rw [map_sub,(a.through n).zero,(b.through n).zero,(D.throughField n).inc,
      through_coeff,← hx] at H'
    unfold d
    rw [map_sub,map_sub,← sub_eq_zero,sub_sub_sub_comm,H',sub_self]
  obtain ⟨t,ht⟩ := Edges.glue eh _ hd
  refine ⟨E,h,onField p E n y,t,res_injective _ C.terminal.high ?_⟩
  erw [← natural,ht,map_sub]
  erw [map_sub,hv,through_proj w y hy.symm]

theorem descends_on_chart [CharZero k] [IsSeparated p] [IsAffine C.T.left] [Surjective C.V.hom]
    {L : Level k} (h : L ≤ E) (hn : 0 < n) (z : global (nextObj (mu (geometricSpace p) n)))
    (v : Sec (mid (mu _ n)) C.V)
    (hv : atTest (SheafLift.proj _) _ v = res _ C.terminal.high z) :
    DescendsFirst L z := by
  let d := res _ C.first.high v - res _ C.second.high v
  have hd : atTest (SheafLift.proj _) _ d = 0 := by
    unfold d
    rw [map_sub,natural,natural,hv,res_comp,res_comp,terminal_comp,terminal_comp,sub_self]
  obtain ⟨x,hx⟩ := exact_at _ _ _ hd
  obtain ⟨F,u,w,hw⟩ := C.pairs.finite_root hn x
  have H : (pair C.first C.second).high = 𝟙 C.pairs.V := by
    apply pair_high_ext (C := C)
    · rw [pair_high_left,Category.id_comp]
    · rw [pair_high_right,Category.id_comp]
  haveI : Surjective (pair (C.first.up u) (C.second.up u)).high.left := by
    rw [pair_up,H]
    exact inferInstanceAs (Surjective (𝟙 C.pairs.V.left))
  haveI : Surjective (C.up u).V.hom := inferInstanceAs (Surjective C.V.hom)
  refine match_first (h.trans u) (C.first.up u) (C.second.up u) z v hv w ?_
  rw [hw]
  exact hx.symm

theorem finite_first [CharZero k] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    (E : Level k) (hn : 0 < n) (z : global (nextObj (mu (geometricSpace p) n))) :
    DescendsFirst E z := by
  let B := base p E
  haveI : CompactSpace B.T.left := compact_base p E
  obtain ⟨F,u,C,hC,a,ha,y,hy⟩ := B.cover (SheafLift.proj (mu (geometricSpace p) n)) z
  have H : a.high = C.terminal.high := (Brauer.terminalTest _).hom_ext _ _
  haveI : Surjective C.V.hom := by rw [H] at ha; exact ha
  exact descends_on_chart (C := C) u hn z y
    (hy.trans (congrArg (fun m => res (nextObj (mu _ n)) m z) H))

end ChartAt

end
end ConjectureE.SheafLift
