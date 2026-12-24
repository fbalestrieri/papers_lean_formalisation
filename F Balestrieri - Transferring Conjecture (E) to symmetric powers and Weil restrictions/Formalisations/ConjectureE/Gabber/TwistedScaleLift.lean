import ConjectureE.Gabber.LineContraction
import ConjectureE.Gabber.ScaleLift

/-! # Lifting twisted maps through a quotient with annihilated kernel -/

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

namespace Scale
variable (D : Scale z W)

theorem lift (u : H.Hom J) (f : F.Hom J) (h : ∀ a x, f.app a x ∈ LinearMap.range (u.app a))
    (k : ∀ a (y : D.line.obj a) (t : H.obj a), u.app a t = 0 → D.value a y • t = 0) :
    ∃ v : (F.tensor D.line).Hom H, ∀ a x, u.app a (v.app a x) =
      f.app a ((contract D.sectionMap F).app a x) := by
  choose v hv using fun a => scale_lift (u.app a) (f.app a) (D.value a) (h a) (k a)
  have he {a b : Point z ⊤} (g : Arrow a b) (x : (F.tensor D.line).obj a) :
      H.map g (v a x) = v b ((F.tensor D.line).map g x) := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,(H.cart g).lin.zero,((F.tensor D.line).cart g).lin.zero,map_zero]
    | add x y hx hy =>
      rw [map_add,(H.cart g).lin.add,((F.tensor D.line).cart g).lin.add,map_add,hx,hy]
    | tmul x y =>
      obtain ⟨t,ht⟩ := h a x
      have hb : u.app b (H.map g t) = f.app b (F.map g x) := by
        rw [← u.natural,ht,f.natural]
      rw [tensor_tmul,hv a x y t ht,hv b _ _ _ hb,(H.cart g).lin.smul]
      exact congrArg (· • H.map g t) (coeff_nat D.sectionMap g y)
  let w : (F.tensor D.line).Hom H := ⟨v,he⟩
  refine ⟨w,fun a x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x y =>
    obtain ⟨t,ht⟩ := h a x
    change u.app a (v a (x ⊗ₜ[a.R] y)) = f.app a (D.value a y • x)
    rw [hv a x y t ht,map_smul,ht,map_smul]

theorem bundle_tensor (h : (F.restrict (le_top : V ≤ ⊤)).Bundle m) :
    ((F.tensor D.line).restrict (le_top : V ≤ ⊤)).Bundle m := by
  have he := h.tensor (D.bundle.restrict (le_top : V ≤ ⊤))
  rw [mul_one] at he
  exact he

end Scale

end Twist

end
end ConjectureE.Gabber
