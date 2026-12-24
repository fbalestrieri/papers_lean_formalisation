import ConjectureE.SheafLift.ReducedLifts

/-! # Compatibility of normalised lifts on arbitrary overlaps -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Support
open Infinitesimal UnitChart
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {U V W T : X.Etale} {A B : Ab X}
local notation "G" => multiplicativeGroup X

variable {m : ℕ} {k : Type} [Field k] (p : X ⟶ space k) [Smooth p]

def Boundary (w : Sec (one G) U) : Prop :=
  ∃ x : Sec (mid G) U, atTest (step G) U x = w ∧ gen (mid G) U x = 0

include p in
theorem supported_unique {x y : Sec (mid G) U}
    (hx : gen (mid G) U x = 0) (hy : gen (mid G) U y = 0)
    (e : atTest (step G) U x = atTest (step G) U y) : x = y := by
  apply sub_eq_zero.mp
  apply step_injective p
  · rw [map_sub,hx,hy,sub_self]
  · rw [map_sub,e,sub_self]

include p in
theorem boundary_local {w : Sec (one G) U}
    (h : ∀ t : U.left, ∃ (V : X.Etale) (i : V ⟶ U),
      t ∈ Set.range i.left ∧ Boundary (res (one G) i w)) : Boundary w := by
  choose V i hi b hb hg using h
  have hc : Covers i := fun t => ⟨t,hi t⟩
  obtain ⟨x,hx⟩ := glue_cover i hc b (by
    intro W s t f g e
    apply supported_unique p
    · rw [gen_res,hg,map_zero]
    · rw [gen_res,hg,map_zero]
    · rw [natural,natural,hb,hb,res_comp,res_comp,e])
  refine ⟨x,eq_cover i hc (fun t => ?_),gen_locally i hc fun t => ?_⟩
  · rw [← natural,hx,hb]
  · rw [hx,hg]

include p in
theorem overlap [IsIntegral U.left] [IsAffine U.left]
    [IsIntegral V.left] [IsAffine V.left] {c : global (one G)} {z : global (two G)}
    {y : Sec (one G) U} {v : Sec (one G) V}
    (hy : atTest (last G) U y = onTest z U) (hv : atTest (last G) V v = onTest z V)
    (gy : gen (one G) U y = 0) (gv : gen (one G) V v = 0)
    (ry : Reduced m (onTest c U) y) (rv : Reduced m (onTest c V) v)
    (f : W ⟶ U) (g : W ⟶ V) :
    Boundary (res (one G) f y - res (one G) g v) := by
  apply boundary_local p
  intro t
  have e : atTest (last G) W (res (one G) f y - res (one G) g v) = 0 := by
    rw [map_sub,natural,natural,hy,hv,onTest_res,onTest_res,sub_self]
  obtain ⟨T,i,_,_,ht,x,hx⟩ := step_at p e t
  refine ⟨T,i,ht,?_⟩
  have h := ry.res p (i ≫ f)
  have h' := rv.res p (i ≫ g)
  rw [onTest_res] at h h'
  rw [map_sub,res_comp,res_comp] at hx ⊢
  exact h.compare p h' (by rw [gen_res,gy,map_zero]) (by rw [gen_res,gv,map_zero]) x hx
end
end ConjectureE.SheafLift.Support
