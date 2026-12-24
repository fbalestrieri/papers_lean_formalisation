import ConjectureE.BrauerGeometry.FibreComparisonCanonical
import ConjectureE.BrauerGeometry.GaloisBasis

/-! # Semilinear Galois action on the weight-corrected fibre -/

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

variable {F L K M : Type} [Field F] [Field L] [Field K] [Field M]
    [Algebra F L] [Algebra F K] [Algebra F M]
    {y : space F ⟶ X} {A : Trivialization y z} (E : Twisted z ⊤ 1)
    {P Q T U : Point A L}

variable [IsAlgClosed L] (P : Point A L)

def action (σ : Gal(L/F)) (w : Dual E P) : Dual E P :=
  compare E (P.conjugate σ) P (change E P σ.toAlgHom w)

theorem action_semilinear : Param.Veronese.Semilinear (action E P) where
  id w := compare_self E P w
  comp σ τ w := by
    change compare E (P.conjugate (σ * τ)) P (change E P (σ * τ).toAlgHom w) =
      compare E (P.conjugate σ) P (change E P σ.toAlgHom
        (compare E (P.conjugate τ) P (change E P τ.toAlgHom w)))
    rw [← compare_change]
    exact (compare_comp E ((P.conjugate τ).conjugate σ) (P.conjugate σ) P
      (change E (P.conjugate τ) σ.toAlgHom (change E P τ.toAlgHom w))).symm
  add σ w u := by rw [action, map_add, map_add]; rfl
  smul σ a w := by rw [action, map_smulₛₗ, map_smul]; rfl

variable {m : ℕ} {a : Twist.Point z ⊤}
    (j : Twist.Arrow a P.C.a) (e : Module.Basis (Fin (m+1)) a.R (E.obj a))

def coordinateAction (σ : Gal(L/F)) (x : Fin (m+1) → L) : Fin (m+1) → L :=
  coordinates E P j e (action E P σ ((coordinates E P j e).symm x))

theorem coordinateAction_coordinates (σ : Gal(L/F)) (w : Dual E P) :
    coordinateAction E P j e σ (coordinates E P j e w) =
      coordinates E P j e (action E P σ w) := by
  rw [coordinateAction,LinearEquiv.symm_apply_apply]

theorem coordinateAction_semilinear :
    Param.Veronese.Semilinear (coordinateAction E P j e) where
  id x := by rw [coordinateAction,(action_semilinear E P).id,LinearEquiv.apply_symm_apply]
  comp σ τ x := by
    rw [coordinateAction,(action_semilinear E P).comp,coordinateAction,coordinateAction,
      LinearEquiv.symm_apply_apply]
  add σ x y := by
    rw [coordinateAction,map_add,(action_semilinear E P).add,map_add]
    rfl
  smul σ r x := by
    rw [coordinateAction,map_smul,(action_semilinear E P).smul,map_smul]
    rfl

end
end ConjectureE.Gabber.Twist.Weight.Fibre
