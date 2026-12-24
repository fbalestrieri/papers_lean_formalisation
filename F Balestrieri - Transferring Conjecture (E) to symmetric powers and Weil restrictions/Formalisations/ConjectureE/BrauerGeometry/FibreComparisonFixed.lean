import ConjectureE.BrauerGeometry.FibreComparisonAction

/-! # Action over the field of a tagged frame -/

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

variable [IsAlgClosed K] (P : Point A L)
    {m : ℕ} {a : Twist.Point z ⊤}
    (j : Twist.Arrow a P.C.a) (e : Module.Basis (Fin (m+1)) a.R (E.obj a))

theorem coordinates_equal_lifts {i i' : L →ₐ[F] K} (h : i = i') (w : Dual E (P.extend i)) :
    coordinates E (P.extend i') j e (compare E (P.extend i) (P.extend i') w) =
      coordinates E (P.extend i) j e w := by
  subst i'
  rw [compare_self]

theorem coordinateAction_lift (i : L →ₐ[F] K) (σ : Gal(K/F))
    (h : ∀ b : L, σ (i b) = i b) (x : Fin (m+1) → K) :
    coordinateAction E (P.extend i) j e σ x = σ ∘ x := by
  have he : σ.toAlgHom.comp i = i := AlgHom.ext h
  let w := (coordinates E (P.extend i) j e).symm x
  have hc := coordinates_equal_lifts E P j e he (change E (P.extend i) σ.toAlgHom w)
  exact hc.trans (congrArg (fun y => σ ∘ y) ((coordinates E (P.extend i) j e).apply_symm_apply x))

/-- The subgroup fixing the lift field acts on coordinates entrywise. -/
theorem coordinateAction_fixed [Algebra L K] [IsScalarTower F L K] :
    ∀ (σ : Gal(K/F)), (∀ b : L, σ (algebraMap L K b) = algebraMap L K b) →
      ∀ x, coordinateAction E (P.extend (IsScalarTower.toAlgHom F L K)) j e σ x = σ ∘ x :=
  coordinateAction_lift E P j e (IsScalarTower.toAlgHom F L K)

end
end ConjectureE.Gabber.Twist.Weight.Fibre
