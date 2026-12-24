import ConjectureE.Gabber.TensorCoordinates

/-! # Evaluation on repeated tensor powers -/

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

namespace Veronese
variable {E : Twisted z ⊤ 1} {a b : Point z ⊤} {σ : a.R →+* S}

def powerEval (v : E.obj a →ₛₗ[σ] S) : (l : ℕ) → (E.power l).obj a →ₛₗ[σ] S
  | 0 => { toFun := σ
           map_add' := map_add _
           map_smul' := fun t x => map_mul σ t x }
  | l+1 => (LinearMap.mul' S S).comp (TensorProduct.map (powerEval v l) v)

theorem powerEval_zero (v : E.obj a →ₛₗ[σ] S) (x : a.R) :
    powerEval v 0 x = σ x := rfl

theorem powerEval_tmul (v : E.obj a →ₛₗ[σ] S) (l : ℕ)
    (x : (E.power l).obj a) (y : E.obj a) :
    powerEval v (l+1) (x ⊗ₜ[a.R] y) = powerEval v l x * v y := by
  change (LinearMap.mul' S S) (TensorProduct.map (powerEval v l) v (x ⊗ₜ[a.R] y)) = _
  rw [TensorProduct.map_tmul,LinearMap.mul'_apply]

def repeatT (x : E.obj a) : (l : ℕ) → (E.power l).obj a
  | 0 => (1 : a.R)
  | l+1 => repeatT x l ⊗ₜ[a.R] x

theorem powerEval_repeat (v : E.obj a →ₛₗ[σ] S) (l : ℕ) (x : E.obj a) :
    powerEval v l (repeatT x l) = v x ^ l := by
  induction l with
  | zero => rw [repeatT,powerEval_zero,map_one,pow_zero]
  | succ l ih => rw [repeatT,powerEval_tmul,ih,pow_succ]

theorem powerEval_change (v : E.obj a →ₛₗ[σ] S) {τ : a.R →+* T}
    (w : E.obj a →ₛₗ[τ] T) (g : S →+* T) (he : g.comp σ = τ) (c : T)
    (h : ∀ x, w x = c * g (v x)) (l : ℕ) (x : (E.power l).obj a) :
    powerEval w l x = c ^ l * g (powerEval v l x) := by
  induction l with
  | zero =>
    change τ x = c^0 * g (σ x)
    rw [pow_zero,one_mul,← he]; rfl
  | succ l ih =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,mul_add (c^(l+1))]
    | tmul x y =>
      rw [powerEval_tmul,powerEval_tmul,ih,h y,map_mul,pow_succ]
      ring

theorem powerEval_nat (f : Arrow a b) (v : E.obj a →ₛₗ[σ] S) {τ : b.R →+* S}
    (w : E.obj b →ₛₗ[τ] S) (he : τ.comp f.hom = σ)
    (h : ∀ x, w (E.map f x) = v x) (l : ℕ) (x : (E.power l).obj a) :
    powerEval w l ((E.power l).map f x) = powerEval v l x := by
  induction l with
  | zero =>
    change τ (f.hom x) = σ x
    exact DFunLike.congr_fun he x
  | succ l ih =>
    induction x using TensorProduct.induction_on with
    | zero => rw [((E.power (l+1)).cart f).lin.zero,map_zero,map_zero]
    | add x y hx hy =>
      rw [((E.power (l+1)).cart f).lin.add,map_add,hx,hy,map_add]
    | tmul x y =>
      rw [show (E.power (l+1)).map f (x ⊗ₜ[a.R] y) =
        (E.power l).map f x ⊗ₜ[b.R] E.map f y from tensor_tmul ..,
        powerEval_tmul,powerEval_tmul,ih,h]

end Veronese

end Twist

end
end ConjectureE.Gabber
