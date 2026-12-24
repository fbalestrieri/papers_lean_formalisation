import ConjectureE.Gabber.TwistedTensor

/-! # Natural isomorphisms of twisted modules -/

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

def Iso.refl (F : Twisted z W r) : F.Iso F where
  app _ := .refl _ _
  natural _ _ := rfl

variable {F H J}

def Iso.symm (e : F.Iso H) : H.Iso F where
  app a := (e.app a).symm
  natural {a b} f x := by
    apply (e.app b).injective
    rw [← e.natural,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

def Iso.trans (e : F.Iso H) (i : H.Iso J) : F.Iso J where
  app a := (e.app a).trans (i.app a)
  natural f x := by simp only [LinearEquiv.trans_apply,i.natural,e.natural]

def Iso.restrict (e : F.Iso H) (i : V ≤ W) : (F.restrict i).Iso (H.restrict i) where
  app a := e.app (a.grow i)
  natural f x := e.natural (f.grow i) x

theorem Iso.bundle (e : F.Iso H) (h : F.Bundle m) : H.Bundle m where
  finite a := by
    haveI := h.finite a
    exact Module.Finite.equiv (e.app a)
  proj a := by
    haveI := h.proj a
    exact Module.Projective.of_equiv (e.app a)
  rank a p := by rw [← Module.rankAtStalk_eq_of_equiv (e.app a),h.rank]

def tensor_source
    (e : ∀ a : Point z W, (F.obj a ⊗[a.R] H.obj a) ≃ₗ[a.R] J.obj a)
    (h : ∀ {a b : Point z W} (f : Arrow a b) (x : F.obj a) (y : H.obj a),
      J.map f (e a (x ⊗ₜ[a.R] y)) = e b (F.map f x ⊗ₜ[b.R] H.map f y)) :
    (F.tensor H).Iso J where
  app := e
  natural {a b} f z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero,(J.cart f).lin.zero,((F.tensor H).cart f).lin.zero,map_zero]
    | add x y hx hy =>
      rw [map_add,(J.cart f).lin.add,((F.tensor H).cart f).lin.add,map_add,hx,hy]
    | tmul x y => rw [tensor_tmul]; exact h f x y

def Iso.tensor {u : ℕ} {K : Twisted z W u} (e : F.Iso H) (i : J.Iso K) :
    (F.tensor J).Iso (H.tensor K) :=
  tensor_source (fun a => TensorProduct.congr (e.app a) (i.app a)) (by
    intro a b f x y
    dsimp only
    erw [TensorProduct.congr_tmul,tensor_tmul,e.natural,i.natural,TensorProduct.congr_tmul])

variable (F H J)

def comm : (F.tensor H).Iso (H.tensor F) :=
  tensor_source (fun a => TensorProduct.comm a.R _ _) (by
    intro a b f x y
    dsimp only
    erw [TensorProduct.comm_tmul,tensor_tmul,TensorProduct.comm_tmul])

def unitLeft : ((scalars z W).tensor F).Iso F :=
  tensor_source (fun a => TensorProduct.lid a.R _) (by
    intro a b f x y
    dsimp only
    erw [TensorProduct.lid_tmul,TensorProduct.lid_tmul,(F.cart f).lin.smul]
    rfl)

end Twisted

end Twist

end
end ConjectureE.Gabber
