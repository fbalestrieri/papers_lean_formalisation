import ConjectureE.SheafLift.PicardFibre
import ConjectureE.SheafLift.GeometricPicard
import ConjectureE.SheafLift.PicardBoundary

/-! # Joint detection of degree-two Kummer classes on a generic fibre and a section -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Pic
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

variable {n : ℕ}

theorem compose_power (n : ℕ) (u : H X) :
    u.comp (Ext.mk₀ (n • 𝟙 (G X))) (add_zero 1) = n • u := by
  induction n with
  | zero => rw [zero_smul,Ext.mk₀_zero,Ext.comp_zero,zero_smul]
  | succ n ih => rw [succ_nsmul,Ext.mk₀_add,Ext.comp_add,ih,Ext.comp_mk₀_id,succ_nsmul]

theorem boundary_zero [Epi (n • 𝟙 (G X))] (x : H X) :
    boundary n x = 0 ↔ ∃ w, x = n • w := by
  constructor
  · intro hx
    obtain ⟨w,hw⟩ := Ext.covariant_sequence_exact₃ (integers X) (power_exact n) x rfl hx
    exact ⟨w,hw.symm.trans (compose_power n w)⟩
  rintro ⟨w,rfl⟩
  rw [← compose_power n w,boundary,Ext.comp_assoc_of_second_deg_zero]
  have e : (Ext.mk₀.{0} (n • 𝟙 (G X))).comp (power_exact n).extClass (zero_add 1) = 0 :=
    (power_exact n).comp_extClass
  rw [e,Ext.comp_zero]

theorem boundary_sub [Epi (n • 𝟙 (G X))] (x y : H X) :
    boundary n (x-y) = boundary n x - boundary n y :=
  map_sub ((power_exact (X := X) n).extClass.postcomp (integers X) (show 1+1=2 from rfl)) x y

open ChowFiniteOrder
variable {k : Type} [Field k] [CharZero k] [IsIntegral X] [IsIntegral T]
    (p : X ⟶ space k) [Smooth p] {f : T ⟶ X} [Smooth f] [Divisor.IntegralOverDivisors f]
    {v : S ⟶ T} {a : S ⟶ Spec X.functionField} (sq : IsPullback v a f (genericMorphism X))

include p sq in
theorem detect {s : X ⟶ T} (hs : s ≫ f = 𝟙 X)
    (hn : 0 < n) (c : Sheaf.H.{0} (rootsOfUnity T n) 2)
    (hc : rootsPullback v n 2 c = 0) (hd : rootsPullback s n 2 c = 0) : c = 0 := by
  haveI : Surjective f := ⟨by
    intro x; exact ⟨s x,congrArg (fun u : X ⟶ X => u x) hs⟩⟩
  haveI := power_epi p hn
  haveI := power_epi (f ≫ p) hn
  haveI := power_epi (v ≫ f ≫ p) hn
  haveI : ∀ t : T, UniqueFactorizationMonoid (T.presheaf.stalk t) :=
    Projection.factorial_stalk (f ≫ p)
  haveI : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    Projection.factorial_stalk p
  have h0 : kummerBrauer T n hn c = 0 := by
    apply generic_fibre_injective p sq
    rw [kummerBrauer_natural,hc,map_zero,map_zero]
  obtain ⟨b,hb⟩ := of_kernel c (congrArg Subtype.val h0)
  let d := b - cohomologicalPullback f 1 (cohomologicalPullback s 1 b)
  have he : boundary n d = c := by
    unfold d
    rw [boundary_sub,← boundary_natural,← boundary_natural,hb,hd,map_zero,
      sub_zero]
  have hz : cohomologicalPullback s 1 d = 0 := by
    unfold d
    rw [map_sub,← cohomologicalPullback_comp,hs,cohomologicalPullback_id,sub_self]
  rw [← he, boundary_zero]
  apply Frame.divisible sq hs hn d hz
  rw [← boundary_zero,← boundary_natural,he,hc]

end
end ConjectureE.SheafLift.Pic
