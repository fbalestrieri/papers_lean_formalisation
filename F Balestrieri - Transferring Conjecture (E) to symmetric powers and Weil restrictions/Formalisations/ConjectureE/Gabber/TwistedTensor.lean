import ConjectureE.Gabber.TwistedModules
import ConjectureE.Gabber.CartesianTensor

/-! # Tensor products and weight addition on twisted modules -/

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

def scalars (z : Representative X n) (W : X.Opens) : Twisted z W 0 where
  obj a := mods a.R a.R
  map f := f.hom
  cart f := Cartesian.ring _
  id _ _ := rfl
  comp _ _ _ := rfl
  weight f u x := by rw [pow_zero,one_smul]; rfl

theorem scalar_bundle (z : Representative X n) (W : X.Opens) : (scalars z W).Bundle 1 where
  finite a := inferInstanceAs (Module.Finite a.R a.R)
  proj a := inferInstanceAs (Module.Projective a.R a.R)
  rank a p := by
    haveI : Nontrivial a.R := p.nontrivial
    change Module.rankAtStalk a.R p = 1
    rw [Module.rankAtStalk_self]
    rfl

def tensor : Twisted z W (r+s) where
  obj a := mods a.R (F.obj a ⊗[a.R] H.obj a)
  map f := (F.cart f).tensorMap (H.cart f)
  cart f := (F.cart f).tensorMap_cart (H.cart f)
  id a x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [Cartesian.tensorMap_zero]
    | add x y hx hy => rw [Cartesian.tensorMap_add,hx,hy]
    | tmul x y => rw [Cartesian.tensorMap_tmul,F.id,H.id]
  comp f g x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [Cartesian.tensorMap_zero]
    | add x y hx hy => simp only [Cartesian.tensorMap_add,hx,hy]
    | tmul x y => simp only [Cartesian.tensorMap_tmul,F.comp,H.comp]
  weight f u x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [Cartesian.tensorMap_zero,smul_zero]
    | add x y hx hy => simp only [Cartesian.tensorMap_add,hx,hy,smul_add]
    | tmul x y =>
      rw [Cartesian.tensorMap_tmul,Cartesian.tensorMap_tmul,F.weight,H.weight,pow_add,
        mul_smul,TensorProduct.tmul_smul,← TensorProduct.smul_tmul']
      exact smul_comm _ _ _

theorem tensor_tmul (f : Arrow a b) (x : F.obj a) (y : H.obj a) :
    (F.tensor H).map f (x ⊗ₜ[a.R] y) = F.map f x ⊗ₜ[b.R] H.map f y :=
  (F.cart f).tensorMap_tmul (H.cart f) x y

theorem Bundle.tensor {F : Twisted z W r} {H : Twisted z W s}
    (h : F.Bundle m) (k : H.Bundle l) : (F.tensor H).Bundle (m*l) where
  finite a := by
    haveI := h.finite a
    haveI := k.finite a
    exact inferInstanceAs (Module.Finite a.R (F.obj a ⊗[a.R] H.obj a))
  proj a := by
    haveI := h.proj a
    haveI := k.proj a
    exact inferInstanceAs (Module.Projective a.R (F.obj a ⊗[a.R] H.obj a))
  rank a p := by
    haveI := h.finite a
    haveI := k.finite a
    haveI := h.proj a
    haveI := k.proj a
    change Module.rankAtStalk (F.obj a ⊗[a.R] H.obj a) p = _
    rw [Module.rankAtStalk_tensorProduct,Pi.mul_apply,h.rank,k.rank]

def power : (d : ℕ) → Twisted z W (r*d)
  | 0 => scalars z W
  | d+1 => (power d).tensor F

theorem Bundle.power {F : Twisted z W r} (h : F.Bundle m) (d : ℕ) :
    (F.power d).Bundle (m^d) := by
  induction d with
  | zero => rw [pow_zero]; exact scalar_bundle _ _
  | succ d ih => rw [pow_succ]; exact ih.tensor h

end Twisted

end Twist

end
end ConjectureE.Gabber
