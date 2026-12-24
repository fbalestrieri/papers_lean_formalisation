import ConjectureE.BrauerGeometry.TensorTransport

/-! # Linear comparisons on fibres of the dual twisted module -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight.Fibre
open SheafLift SheafLift.RootTrace Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n : ℕ}
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

open Twist.Veronese
variable {a b : Twist.Point z ⊤} {L K : Type} [Field L] [Field K]
    (E : Twisted z ⊤ 1) {σ : a.R →+* L} {τ : b.R →+* L}

def precompose (g : Twist.Arrow a b) (e : τ.comp g.hom = σ) :
    (E.obj b →ₛₗ[τ] L) ≃ₗ[L] (E.obj a →ₛₗ[σ] L) :=
  LinearEquiv.ofBijective
    ({ toFun := restrictForm g e
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
       (E.obj b →ₛₗ[τ] L) →ₗ[L] (E.obj a →ₛₗ[σ] L))
    ⟨restrictForm_injective g e,by
      intro v
      obtain ⟨w,hw⟩ := extendForm g e v
      exact ⟨w,DFunLike.ext _ _ hw⟩⟩

def postcompose (σ : a.R →+* L) (φ : L →+* K) :
    (E.obj a →ₛₗ[σ] L) →ₛₗ[φ] (E.obj a →ₛₗ[φ.comp σ] K) where
  toFun w :=
    { toFun := fun x => φ (w x)
      map_add' := by intro x y; rw [map_add,map_add]
      map_smul' := by intro c x; rw [map_smulₛₗ,smul_eq_mul,map_mul];rfl }
  map_add' := by intro v w; exact DFunLike.ext _ _ (fun x => map_add φ _ _)
  map_smul' := by intro c w; exact DFunLike.ext _ _ (fun x => map_mul φ _ _)

def basisDual {m : ℕ} (e : Module.Basis (Fin (m+1)) a.R (E.obj a)) (σ : a.R →+* L) :
    (E.obj a →ₛₗ[σ] L) ≃ₗ[L] (Fin (m+1) → L) where
  toFun v i := v (e i)
  invFun v := evalBasis e σ v
  left_inv v := evalBasis_uniq e v
  right_inv v := funext (evalBasis_eq e σ v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end ConjectureE.Gabber.Twist.Weight.Fibre
