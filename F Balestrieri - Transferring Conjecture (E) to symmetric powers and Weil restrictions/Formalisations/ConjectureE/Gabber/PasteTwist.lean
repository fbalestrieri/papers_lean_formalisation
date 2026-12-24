import ConjectureE.Gabber.TwistedPasting

/-! # The weight and rank of a pasted twisted module -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

open OpenPair
variable {U : X.Opens}

namespace Cut
variable (D : Cut z W U) (E : Cut z W V) {F : Twisted z U r} {H : Twisted z V r}
    (e : (F.restrict (show U ⊓ V ≤ U from inf_le_left)).Iso (H.restrict inf_le_right))

theorem scale (D : Cut z W U) (F : Twisted z U r) (f : Arrow a b)
    (u : Sec (μ X n) b.P.test) (x : F.obj (D.pt a)) :
    F.map (D.map (f.adjust u)) x =
      algebraMap b.R (Left (D.x b)) ((b.P.scalar u).val ^ r) • F.map (D.map f) x := by
  rw [D.map_adjust,F.weight,map_pow]
  exact congrArg (fun q : Left (D.x b) => q ^ r • F.map (D.map f) x)
    (congrArg Units.val (Probe.scalar_res (Arrow.toAway b (D.x b)).base u))

def paste (h : ∀ a, IsUnit (D.x a + E.x a)) : Twisted z W r where
  obj a := (D.datum E e a).glue
  map f := D.transition E e f
  cart f := D.transition_cart E e h f
  id a p := by
    apply (D.datum E e a).ext
    · rw [left_apply,map_id,F.id]
    · rw [right_apply,map_id,H.id]
  comp {a b c} f g p := by
    apply (D.datum E e c).ext
    · simp only [left_apply,F.comp,map_trans]
    · simp only [right_apply,H.comp,map_trans]
  weight {a b} f u p := by
    apply (D.datum E e b).ext
    · rw [(D.datum E e b).left_linear.smul,left_apply,left_apply]
      exact D.scale F f u _
    · rw [(D.datum E e b).right_linear.smul,right_apply,right_apply]
      exact E.scale H f u _

theorem paste_bundle (h : ∀ a, IsUnit (D.x a + E.x a)) {m : ℕ}
    (hf : F.Bundle m) (hg : H.Bundle m) : (D.paste E e h).Bundle m := by
  have K (a : Point z W) : Module.Finite a.R (D.datum E e a).glue ∧
      Module.Projective a.R (D.datum E e a).glue ∧
      ∀ p : PrimeSpectrum a.R, Module.rankAtStalk (D.datum E e a).glue p = m := by
    haveI : Module.Finite (Left (D.x a)) (D.datum E e a).M := hf.finite (D.pt a)
    haveI : Module.Finite (Left (E.x a)) (D.datum E e a).N := hg.finite (E.pt a)
    haveI : Module.Projective (Left (D.x a)) (D.datum E e a).M := hf.proj (D.pt a)
    haveI : Module.Projective (Left (E.x a)) (D.datum E e a).N := hg.proj (E.pt a)
    exact (D.datum E e a).bundle (h a) (hf.rank (D.pt a)) (hg.rank (E.pt a))
  exact ⟨fun a => (K a).1,fun a => (K a).2.1,fun a => (K a).2.2⟩

end Cut

end Twist

end
end ConjectureE.Gabber
