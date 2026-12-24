import ConjectureE.Gabber.LocalDetection

/-! # Contraction by a section of the dual of an invertible module -/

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

open scoped TensorProduct
open Twisted
variable {F H J : Twisted z ⊤ r} {m : ℕ}

variable {L : Twisted z ⊤ 0} (s : L.Hom (scalars z ⊤))

abbrev coeff (a : Point z ⊤) : L.obj a →ₗ[a.R] a.R := s.app a

theorem coeff_nat {a b : Point z ⊤} (f : Arrow a b) (x : L.obj a) :
    f.hom (coeff s a x) = coeff s b (L.map f x) := s.natural f x

def contract (F : Twisted z ⊤ r) : (F.tensor L).Hom F where
  app a := (TensorProduct.rid a.R (F.obj a)).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : F.obj a →ₗ[a.R] F.obj a) (coeff s a))
  natural {a b} f x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,(F.cart f).lin.zero,((F.tensor L).cart f).lin.zero,map_zero]
    | add x y hx hy =>
      rw [map_add,(F.cart f).lin.add,((F.tensor L).cart f).lin.add,map_add,hx,hy]
    | tmul x y =>
      rw [tensor_tmul]
      change F.map f (coeff s a y • x) = coeff s b (L.map f y) • F.map f x
      rw [(F.cart f).lin.smul,coeff_nat]

theorem contract_bijective (F : Twisted z ⊤ r) (a : Point z ⊤)
    (h : Function.Bijective (s.app a)) : Function.Bijective ((contract s F).app a) :=
  (TensorProduct.rid a.R (F.obj a)).bijective.comp
    (TensorProduct.congr (LinearEquiv.refl a.R (F.obj a))
      (LinearEquiv.ofBijective (coeff s a) h)).bijective

/-- A line with chosen section of its dual, invertible on a prescribed open. -/
structure Scale (z : Representative X n) (W : X.Opens) where
  line : Twisted z ⊤ 0
  bundle : line.Bundle 1
  sectionMap : line.Hom (scalars z ⊤)
  invertible : sectionMap.BijectiveOn W

namespace Scale
variable (D : Scale z W)

abbrev value (a : Point z ⊤) := coeff D.sectionMap a

def Cuts : Prop :=
  ∀ (a : Point z ⊤) (x : D.line.obj a), IsUnit (D.value a x) → a.P.Inside W

def one (z : Representative X n) (W : X.Opens) : Scale z W where
  line := scalars z ⊤
  bundle := scalar_bundle _ _
  sectionMap := (Iso.refl _).hom
  invertible _ _ := Function.bijective_id

def combine (E : Scale z W) : Scale z W where
  line := D.line.tensor E.line
  bundle := by simpa using D.bundle.tensor E.bundle
  sectionMap := D.sectionMap.comp (contract E.sectionMap D.line)
  invertible a h := (D.invertible a h).comp
    (contract_bijective _ _ _ (E.invertible a h))

def power : ℕ → Scale z W
  | 0 => one z W
  | d+1 => (power d).combine D

end Scale

end Twist

end
end ConjectureE.Gabber
