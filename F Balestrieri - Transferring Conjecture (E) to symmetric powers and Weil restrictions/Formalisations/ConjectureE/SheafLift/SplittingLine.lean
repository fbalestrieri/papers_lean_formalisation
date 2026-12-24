import ConjectureE.SheafLift.SplitPoints
import ConjectureE.SheafLift.PointedCharts

/-! # Splitting cohomology on the entire affine line -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal NormalOpen Polynomial
open scoped TensorProduct nonZeroDivisors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

attribute [local instance] Polynomial.algebra field_etale constants_etale smooth_line

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

def extendLine (j : K →ₐ[k] L) : K[X] →ₐ[k[X]] L[X] where
  __ := mapRingHom j.toRingHom
  commutes' p := by
    change (p.map (algebraMap k K)).map j.toRingHom = p.map (algebraMap k L)
    rw [map_map,show j.toRingHom.comp (algebraMap k K) = algebraMap k L from j.comp_algebraMap]

theorem enlarge [FiniteDimensional k K] [FiniteDimensional k L] [IsGalois k K] [IsGalois k L]
    {a : lineClass k} {s : k[X]} (j : K →ₐ[k] L)
    (h : Lifts (gm k[X]) (value a (lineOpen k K s))) :
    Lifts (gm k[X]) (value a (lineOpen k L s)) := by
  let f := extendLine j
  have H := h.restrict (arrow (onBasic f (algebraMap k[X] K[X] s)))
  rw [res_value] at H
  rw [f.commutes] at H
  exact H

theorem splits_line (k : Type) [Field k] [CharZero k] : SplitsLine k := by
  intro a
  obtain ⟨K,_,_,_,_,s,hs,hl⟩ := generic_line a
  obtain ⟨B,_,_,_,x,hx⟩ := affine_top (last (gm k[X])) a
  let Ω := AlgebraicClosure k
  haveI : IsGalois k Ω := { }
  let j : K →ₐ[k] Ω := IsAlgClosed.lift (R := k)
  obtain ⟨M,i,hM⟩ := support_roots (B := B) j s
  refine ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  exact glue_with_points (Family.lineBase k) hs (enlarge i hl)
    (show Lifts (gm k[X]) (value a (test k[X] B)) from ⟨x,hx⟩) (rational_points hs hM)

theorem line_agreement_charZero (k : Type) [Field k] [CharZero k] : Brauer.LineAgreement k :=
  line_agreement (splits_line k)

end
end ConjectureE.SheafLift
