import ConjectureE.Gabber.TwistIsomorphisms
import ConjectureE.Gabber.CartesianBases
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! # Copies and the trivial twisted module of finite rank -/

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

def copies (i : ℕ) : Twisted z W r where
  obj a := mods a.R (Fin i → F.obj a)
  map f x j := F.map f (x j)
  cart f := (F.cart f).pi _
  id a x := funext fun j => F.id a (x j)
  comp f g x := funext fun j => F.comp f g (x j)
  weight f u x := funext fun j => F.weight f u (x j)

theorem Bundle.copies {F : Twisted z W r} (h : F.Bundle m) (i : ℕ) :
    (F.copies i).Bundle (i*m) where
  finite a := by
    haveI := h.finite a
    exact inferInstanceAs (Module.Finite a.R (Fin i → F.obj a))
  proj a := by
    haveI := h.proj a
    haveI := h.finite a
    exact ((pack a.R (F.obj a)).copies i).proj
  rank a p := by
    haveI := h.finite a
    haveI := h.proj a
    exact FinProj.HasRank.copies (A := pack a.R (F.obj a)) (h.rank a) i p

def Iso.copies {F : Twisted z W r} {H : Twisted z W s} (e : F.Iso H) (i : ℕ) :
    (F.copies i).Iso (H.copies i) where
  app a := LinearEquiv.piCongrRight (fun _ => e.app a)
  natural f x := funext fun j => e.natural f (x j)

abbrev standard (z : Representative X n) (W : X.Opens) (i : ℕ) := (scalars z W).copies i

theorem standard_bundle (z : Representative X n) (W : X.Opens) (i : ℕ) :
    (standard z W i).Bundle i := by
  simpa only [mul_one] using (scalar_bundle z W).copies i

def tensor_standard (i : ℕ) : (F.tensor (standard z W i)).Iso (F.copies i) :=
  tensor_source (fun a => TensorProduct.piScalarRight a.R a.R (F.obj a) (Fin i)) (by
    intro a b f x y
    funext j
    exact (F.cart f).lin.smul (y j) x)

def copies_tensor (i : ℕ) : (F.tensor (H.copies i)).Iso ((F.tensor H).copies i) :=
  tensor_source (fun a => TensorProduct.piRight a.R a.R (F.obj a) (fun _ : Fin i => H.obj a)) (by
    intro a b f x y
    funext j
    exact F.tensor_tmul H f x (y j))

def scalar_standard (z : Representative X n) (W : X.Opens) :
    (scalars z W).Iso (standard z W 1) where
  app _ :=
    { toFun := fun x _ => x
      invFun := fun y => y 0
      left_inv := fun _ => rfl
      right_inv := fun y => funext fun i => congrArg y (Subsingleton.elim 0 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  natural _ _ := rfl

end Twisted

end Twist

end
end ConjectureE.Gabber
