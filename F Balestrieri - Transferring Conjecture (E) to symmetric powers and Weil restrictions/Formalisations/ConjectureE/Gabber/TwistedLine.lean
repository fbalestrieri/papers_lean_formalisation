import ConjectureE.Gabber.TwistFactors

/-! # Existence of a twisted line when the Kummer class vanishes -/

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
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

namespace Primitive
variable (p : Primitive z W)

def data (r : ℕ) : LocalData p.tags r where
  obj {a} _ := mods a.R a.R
  map s t f x := (p.coeff s t f).val ^ r * f.hom x
  cart s t f := by
    have e := Cartesian.ring_unit f.hom (p.coeff s t f ^ r)
    rw [Units.val_pow_eq_pow_val] at e
    exact e
  id s x := by rw [coeff,p.factor_id,Probe.scalar_zero,Units.val_one,one_pow,one_mul]; rfl
  comp s t u f g x := by
    rw [p.coeff_comp,map_mul,map_pow,mul_pow]
    change _ = _ * g.hom (f.hom x)
    exact mul_left_comm _ _ _ |>.trans (mul_assoc _ _ _).symm
  weight s t f u x := by
    rw [p.coeff_adjust,mul_pow]
    change _ = _ * ((p.coeff s t f).val ^ r * f.hom x)
    rw [mul_assoc,mul_left_comm]
    rfl

theorem data_bundle (r : ℕ) : (p.data r).Bundle 1 where
  finite {a} _ := inferInstanceAs (Module.Finite a.R a.R)
  proj {a} _ := inferInstanceAs (Module.Projective a.R a.R)
  rank {a} _ q := by
    haveI : Nontrivial a.R := q.nontrivial
    change Module.rankAtStalk a.R q = 1
    rw [Module.rankAtStalk_eq_finrank_of_free,Module.finrank_self]
    rfl

theorem line (z : Representative X n) (W : X.Opens)
    (h : rootsPullback W.ι n 2 (classOf.{0} z) = 0) (r : ℕ) :
    ∃ F : Twisted z W r, F.Bundle 1 := by
  obtain ⟨p⟩ := of_vanish z W h
  obtain ⟨F,hF,_⟩ := (p.data_bundle r).realize
  exact ⟨F,hF⟩

end Primitive

end Twist

end
end ConjectureE.Gabber
