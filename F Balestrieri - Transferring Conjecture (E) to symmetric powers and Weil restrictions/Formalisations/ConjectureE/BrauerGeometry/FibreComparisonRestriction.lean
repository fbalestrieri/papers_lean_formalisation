import ConjectureE.BrauerGeometry.FibreComparisonForms
import ConjectureE.BrauerGeometry.FibrePoints

/-! # Weight-corrected restriction of fibre functionals -/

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
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

variable {F L K M : Type} [Field F] [Field L] [Field K] [Field M]
    [Algebra F L] [Algebra F K] [Algebra F M]
    {y : space F ⟶ X} {A : Trivialization y z} (E : Twisted z ⊤ 1)
    {P Q T U : Point A L}

abbrev Dual (E : Twisted z ⊤ 1) (P : Point A L) := E.obj P.C.a →ₛₗ[P.scalar] L

namespace Arrow
def factor (u : Arrow P Q) : Lˣ :=
  Units.map Q.r.toMonoidHom (A.unit P.tag Q.tag u.g)

theorem factor_id (P : Point A L) : factor (ident P) = 1 := by
  change Units.map P.r.toMonoidHom (A.unit _ _ (Map.ident _)) = _
  rw [A.id,map_one]

theorem factor_comp (u : Arrow P Q) (v : Arrow Q T) :
    factor (u.comp v) = factor u * factor v := by
  change Units.map T.r.toMonoidHom (A.unit _ _ (u.g.comp v.g)) = _
  rw [A.comp P.tag Q.tag T.tag,map_mul]
  have h : Units.map T.r.toMonoidHom
      (Units.map v.g.base.hom.toMonoidHom (A.unit P.tag Q.tag u.g)) = factor u := by
    apply Units.ext
    exact DFunLike.congr_fun v.eqn _
  rw [h];rfl

theorem factor_adjust (u : Arrow P Q) (a : Sec (μ X n) Q.C.a.P.test) :
    factor (u.adjust a) = factor u * Units.map Q.scalar.toMonoidHom (Q.C.a.P.scalar a) := by
  change Units.map Q.r.toMonoidHom (A.unit _ _ (u.g.adjust a)) = _
  rw [A.adjust,map_mul]
  rfl

/-- The factor compensates the weight of the pullback functional. -/
def restrict (u : Arrow P Q) : Dual E Q ≃ₗ[L] Dual E P :=
  (precompose E u.g.twist u.scalar_comp).trans (LinearEquiv.smulOfUnit (factor u)⁻¹)

theorem restrict_apply (u : Arrow P Q) (w : Dual E Q) (x : E.obj P.C.a) :
    u.restrict E w x = (u.factor⁻¹).val * w (E.map u.g.twist x) := rfl

theorem restrict_id (P : Point A L) (w : Dual E P) : (ident P).restrict E w = w := by
  apply DFunLike.ext
  intro x
  rw [restrict_apply,factor_id,inv_one,Units.val_one,one_mul]
  exact congrArg w (E.id _ _)

theorem restrict_comp (u : Arrow P Q) (v : Arrow Q T) (w : Dual E T) :
    (u.comp v).restrict E w = u.restrict E (v.restrict E w) := by
  apply DFunLike.ext
  intro x
  rw [restrict_apply,restrict_apply,restrict_apply,factor_comp,mul_inv,Units.val_mul,
    E.comp,mul_assoc]
  rfl

theorem restrict_adjust (u : Arrow P Q) (a : Sec (μ X n) Q.C.a.P.test) (w : Dual E Q) :
    (u.adjust a).restrict E w = u.restrict E w := by
  apply DFunLike.ext
  intro x
  rw [restrict_apply,restrict_apply,factor_adjust,mul_inv,Units.val_mul,mul_assoc]
  change _ * (_ * w (E.map (u.g.twist.adjust a) x)) = _
  rw [E.weight,pow_one,map_smulₛₗ,smul_eq_mul]
  exact congrArg ((u.factor⁻¹).val * ·)
    ((Units.map Q.scalar.toMonoidHom (Q.C.a.P.scalar a)).inv_mul_cancel_left _)

end Arrow

end
end ConjectureE.Gabber.Twist.Weight.Fibre
