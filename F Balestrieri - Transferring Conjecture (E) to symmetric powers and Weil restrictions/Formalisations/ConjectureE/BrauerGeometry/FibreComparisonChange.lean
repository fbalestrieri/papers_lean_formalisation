import ConjectureE.BrauerGeometry.FibreComparisonRestriction

/-! # Coefficients and restriction along field embeddings -/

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

def change (P : Point A L) (i : L →ₐ[F] K) :
    Dual E P →ₛₗ[i.toRingHom] Dual E (P.extend i) :=
  postcompose E P.scalar i.toRingHom

theorem change_apply (P : Point A L) (i : L →ₐ[F] K) (v : Dual E P) (x : E.obj P.C.a) :
    change E P i v x = i (v x) := rfl

theorem Arrow.factor_change (u : Arrow P Q) (i : L →ₐ[F] K) :
    (u.extend i).factor = Units.map i.toRingHom.toMonoidHom u.factor := rfl

theorem Arrow.restrict_change (u : Arrow P Q) (i : L →ₐ[F] K) (w : Dual E Q) :
    (u.extend i).restrict E (change E Q i w) = change E P i (u.restrict E w) := by
  apply DFunLike.ext
  intro x
  rw [Arrow.restrict_apply,change_apply,change_apply,Arrow.restrict_apply,map_mul,u.factor_change,
    ← map_inv]
  rfl

variable {m : ℕ} (P : Point A L) {a : Twist.Point z ⊤}
    (j : Twist.Arrow a P.C.a) (e : Module.Basis (Fin (m+1)) a.R (E.obj a))

/-- Coordinates from a frame below a tagged point. -/
def coordinates : Dual E P ≃ₗ[L] (Fin (m+1) → L) :=
  (precompose E j rfl (τ := P.scalar)).trans (basisDual E e _)

end
end ConjectureE.Gabber.Twist.Weight.Fibre
