import ConjectureE.Gabber.PowerEvaluation

/-! # Proportionality of linear functionals from tensor coordinates -/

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

variable (D : Coordinates E)

def values (x : D.L.obj a) (v : E.obj a →ₛₗ[σ] S) (i : Fin (D.d+1)) : S :=
  powerEval v n ((D.s i).app a x)

def Full (x : D.L.obj a) : Prop :=
  Submodule.span a.R (Set.range (fun i => (D.s i).app a x)) = ⊤

theorem values_smul (t : a.R) (x : D.L.obj a) (v : E.obj a →ₛₗ[σ] S) (i : Fin (D.d+1)) :
    values D (t • x) v i = σ t * values D x v i := by
  rw [values,values,map_smul]
  exact map_smulₛₗ (powerEval v n) t ((D.s i).app a x)

theorem values_nat (f : Arrow a b) (x : D.L.obj a) (v : E.obj a →ₛₗ[σ] S)
    {τ : b.R →+* S} (w : E.obj b →ₛₗ[τ] S) (he : τ.comp f.hom = σ)
    (h : ∀ y, w (E.map f y) = v y) :
    values D (D.L.map f x) w = values D x v := by
  funext i
  rw [values,values,← (D.s i).natural]
  exact powerEval_nat f v w he h _ _

theorem values_change (x : D.L.obj a) (v : E.obj a →ₛₗ[σ] S) {τ : a.R →+* T}
    (w : E.obj a →ₛₗ[τ] T) (g : S →+* T) (he : g.comp σ = τ) (c : T)
    (h : ∀ y, w y = c * g (v y)) (i : Fin (D.d+1)) :
    values D x w i = c^n * g (values D x v i) :=
  powerEval_change v w g he c h _ _

end Veronese

end Twist

end
end ConjectureE.Gabber
