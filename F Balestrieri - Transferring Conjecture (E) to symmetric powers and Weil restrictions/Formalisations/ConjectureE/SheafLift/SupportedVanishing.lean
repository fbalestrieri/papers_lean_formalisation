import ConjectureE.SheafLift.GlueLifts
import ConjectureE.SheafLift.TorsorClasses

/-! # Vanishing of generically trivial torsion classes on smooth varieties -/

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

variable {k : Type} [Field k] [CharZero k] (p : X ⟶ space k) [Smooth p]

include p in
theorem supported_torsion [IsIntegral X] (z : global (two G))
    (hz : gen (two G) (Brauer.topTest X) z = 0)
    (m : ℕ) (hm : Lifts G ((m+1) • z)) : Lifts G z := by
  haveI : IsIntegral (Brauer.topTest X).left := ‹IsIntegral X›
  obtain ⟨c,hc,gc⟩ := supported_lift (z := (m+1) • z)
    (by rw [map_nsmul,hz,smul_zero]) hm
  choose T i hT ha hi y hy gy ry using reduced_lift_at p m hz hc gc
  have e (x) : i x = toTop (T x) := (Brauer.terminalTest _).hom_ext _ _
  simp only [e] at hi hy ry
  apply glue_lifts p y _ (fun x => ⟨x,hi x⟩) hy
  intro V a b
  exact overlap p (z := z) (c := c) (hy a.1) (hy b.1) (gy a.1) (gy b.1)
    (ry a.1) (ry b.1) a.2 b.2

include p in
theorem lift_from_open [IsIntegral X] (z : global (two G))
    {n : ℕ} (hn : 0 < n) (ht : n • cohom G z = 0)
    [Nonempty U.left] (j : U ⟶ Brauer.topTest X) [IsOpenImmersion j.left]
    (h : Lifts G (res _ j z)) : Lifts G z := by
  haveI : IsIntegral (Brauer.topTest X).left := ‹IsIntegral X›
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := extend_mid j x
  let w := z - atTest (last G) _ y
  have hw : gen (two G) _ w = 0 := by
    apply gen_of_nonempty j
    unfold w
    rw [map_sub,← natural,hy,hx,sub_self]
  have hc : cohom G z = cohom G w := cohom_eq.mpr ⟨y,by simp [w]⟩
  apply cohom_vanish.mp
  rw [hc]
  apply cohom_vanish.mpr
  apply supported_torsion p _ hw m
  apply cohom_vanish.mp
  rw [show cohom G ((m+1) • w) = (m+1) • cohom G w from map_nsmul (cohomMap G) (m+1) w,
    ← hc]
  exact ht
end
end ConjectureE.SheafLift.Support
