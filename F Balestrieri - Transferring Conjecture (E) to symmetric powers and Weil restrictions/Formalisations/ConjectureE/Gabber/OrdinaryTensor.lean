import ConjectureE.Gabber.TrivialTwists
import ConjectureE.Gabber.OrdinaryTwists

/-! # Descent of tensor products, powers and copies -/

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

namespace Twisted
variable (F : Twisted z W r)

open scoped TensorProduct
variable {s t m l : ℕ} (H : Twisted z W s) (J : Twisted z W t)

namespace Ordinary
variable {F H J} {U : Probe X}

def scal (z : Representative X n) (W : X.Opens) (U : Probe X) :
    (scalars z W).Ordinary U where
  obj := mods U.R U.R
  inc _ f := f.hom
  cart _ f := Cartesian.ring f.hom
  natural _ _ _ := rfl

def copies (E : F.Ordinary U) (d : ℕ) : (F.copies d).Ordinary U where
  obj := mods U.R (Fin d → E.obj)
  inc a f x j := E.inc a f (x j)
  cart a f := (E.cart a f).pi _
  natural f i x := funext fun j => E.natural f i (x j)

def transport (E : F.Ordinary U) (e : F.Iso H) : H.Ordinary U where
  obj := E.obj
  inc a f x := e.app a (E.inc a f x)
  cart a f := (Cartesian.of_equiv (e.app a)).comp (E.cart a f)
  natural f i x := by rw [e.natural,E.natural]

def tensor (E : F.Ordinary U) (K : H.Ordinary U) : (F.tensor H).Ordinary U where
  obj := mods U.R (E.obj ⊗[U.R] K.obj)
  inc a f := (E.cart a f).tensorMap (K.cart a f)
  cart a f := (E.cart a f).tensorMap_cart (K.cart a f)
  natural {a b} f i x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [Cartesian.tensorMap_zero,((F.tensor H).cart i).lin.zero,Cartesian.tensorMap_zero]
    | add x y hx hy =>
      rw [Cartesian.tensorMap_add,((F.tensor H).cart i).lin.add,Cartesian.tensorMap_add,hx,hy]
    | tmul x y => rw [Cartesian.tensorMap_tmul,tensor_tmul,E.natural,K.natural,Cartesian.tensorMap_tmul]

def power (E : F.Ordinary U) : (d : ℕ) → (F.power d).Ordinary U
  | 0 => scal _ _ _
  | d+1 => (power E d).tensor E

theorem power_obj (E : F.Ordinary U) [Module.Finite U.R E.obj]
    [Module.Projective U.R E.obj] (d : ℕ) :
    (E.power d).obj = mods U.R ((pack U.R E.obj).power d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change mods U.R ((E.power d).obj ⊗[U.R] E.obj) = _
    rw [ih]
    rfl

end Ordinary

end Twisted

end Twist

end
end ConjectureE.Gabber
