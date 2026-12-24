import ConjectureE.Brauer.BrauerBaseChange

/-! # Descent of Brauer evaluation and the affine line

The two specialization maps at 0 and 1 control all the finite-family
relations. This file records the precise reduction and the induced
functorial pairings when the two specializations agree.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open scoped Polynomial
namespace ConjectureE.Brauer
open ZeroCycle Family
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] Family.parameter_finite Family.parameter_flat Family.line_ft

variable (k : Type u) [Field k]

def LineAgreement : Prop :=
  brauerPullback (atMap (0 : k)) = brauerPullback (atMap (1 : k))

variable {k} [CharZero k] {X Y : Scheme.{u}}

theorem descends_of_line (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (h : LineAgreement k) :
    relations p ≤ (eval p).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  change FiberDifference p z at hz
  cases hz with
  | mk A g hg =>
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    apply AddMonoidHom.ext
    intro b
    rw [eval_fiber, eval_fiber, show brauerPullback (atMap (0 : k)) = _ from h]

theorem trace_id (b : Br X) : finiteFlatBrauerTrace (𝟙 X) b = b := by
  haveI := finiteFlatDirectImage_exact (𝟙 X)
  have H := finiteFlatTransfer_pullback (𝟙 X) 1
    (fun x => congrFun (Scheme.Hom.finrank_eq_one_of_isIso (𝟙 X)) x) b
  rw [brauerPullback_id, AddMonoidHom.id_apply, one_smul] at H
  exact H

variable (p : X ⟶ Spec (.of k)) [IsProper p] (h : LineAgreement k)

def chowEval : CH0 p →+ Br X →+ FieldBr k :=
  QuotientAddGroup.lift _ (eval p) (descends_of_line p h)

end
end ConjectureE.Brauer
