import ConjectureE.SheafLift.SupportedBoundary
import ConjectureE.SheafLift.FamilyAdjustment

/-! # Gluing lifts with compatible germs -/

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

variable {k : Type} [Field k] (p : X ⟶ space k) [Smooth p]
    {ι : Type} {Tst : ι → X.Etale}

abbrev sample (y : ∀ i, Sec (one G) (Tst i)) {V : X.Etale} (a : Tags Tst V) :=
  res (one G) a.2 (y a.1)

theorem sample_res (y : ∀ i, Sec (one G) (Tst i)) (a : Tags Tst U) (l : V ⟶ U) :
    res (one G) l (sample y a) = sample y (pullTag l a) := res_comp _ _ _ _

include p in
theorem adjust_lifts (y : ∀ i, Sec (one G) (Tst i))
    (h : ∀ (V : X.Etale) (a b : Tags Tst V), Boundary (sample y a - sample y b)) :
    ∃ t : ∀ i, Sec (mid G) (Tst i), ∀ (V : X.Etale) (a b : Tags Tst V),
      atTest (step G) V (res (mid G) a.2 (t a.1) - res (mid G) b.2 (t b.1)) =
        sample y a - sample y b := by
  classical
  choose d hd hg using h
  let s (V : X.Etale) (a : Tags Tst V) : Sec (mid G) V :=
    d V a (Classical.choice (show Nonempty (Tags Tst V) from ⟨a⟩))
  have hs (V : X.Etale) (a b : Tags Tst V) :
      atTest (step G) V (s V a - s V b) = sample y a - sample y b := by
    rw [map_sub]
    unfold s
    rw [hd,hd,sub_sub_sub_cancel_right]
  have gs (V : X.Etale) (a b : Tags Tst V) :
      gen (mid G) V (s V a - s V b) = 0 := by
    unfold s
    rw [map_sub,hg,hg,sub_self]
  haveI := injective_underlying (mid G)
  obtain ⟨t,ht⟩ := adjust_family Tst (I := (mid G).obj) s
  refine ⟨t,fun V a b => ?_⟩
  have he : res (mid G) a.2 (t a.1) - res (mid G) b.2 (t b.1) = s V a - s V b := by
    apply ht
    intro W l
    change _ = res (mid G) l (s V a - s V b)
    apply supported_unique p (gs _ _ _)
    · rw [gen_res,gs,map_zero]
    · rw [hs,natural,hs,map_sub,sample_res,sample_res]
  rw [he,hs]

include p in
theorem glue_lifts {z : global (two G)} (y : ∀ i, Sec (one G) (Tst i))
    (h : ∀ (V : X.Etale) (a b : Tags Tst V), Boundary (sample y a - sample y b))
    (hc : Covers (fun i => toTop (Tst i)))
    (hy : ∀ i, atTest (last G) _ (y i) = onTest z (Tst i)) :
    Lifts G z := by
  obtain ⟨t,ht⟩ := adjust_lifts p y h
  let u := fun i => y i - atTest (step G) _ (t i)
  obtain ⟨w,hw⟩ := glue_cover _ hc u (by
    intro V i j a b _
    have e := ht V ⟨i,a⟩ ⟨j,b⟩
    change atTest (step G) V (res _ a (t i) - res _ b (t j)) = res _ a (y i) - res _ b (y j) at e
    unfold u
    rw [map_sub,map_sub,← natural,← natural]
    rw [map_sub] at e
    linear_combination (norm := abel) -e)
  refine ⟨w,eq_cover _ hc fun i => ?_⟩
  rw [← natural,hw]
  unfold u
  rw [map_sub,last_zero,sub_zero,hy]
end
end ConjectureE.SheafLift.Support
