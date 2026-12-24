import ConjectureE.Brauer.BrauerDescent
import ConjectureE.Brauer.BrauerAlgClosed

/-! # Evaluation on modified local Chow groups

At a real place corestriction of the evaluation of a complex cycle
vanishes, so evaluation factors through the quotient by norms. The
constant-class formula uses any integral lift of the modified degree.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE
open ZeroCycle Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] [NumberField k] {X Y : Scheme.{0}}

instance Place.charZeroAt (v : Place k) : CharZero v.FieldAt :=
  charZero_of_injective_ringHom (algebraMap k v.FieldAt).injective

instance Place.charZeroFinite (v : FinitePlace k) : CharZero (Place.finite v).FieldAt :=
  Place.charZeroAt _

namespace Brauer

variable (s : Y ⟶ Spec (.of ℝ)) [IsProper s] (h : LineAgreement ℝ)

theorem real_norms_le_ker : CH0.norms ℂ s ≤ (chowEval s h).ker := by
  rintro _ ⟨z,rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  apply AddMonoidHom.ext
  exact eval_complex_norm s z

def realEval : CH0.RealModified s →+ Br Y →+ FieldBr ℝ :=
  QuotientAddGroup.lift _ (chowEval s h) (real_norms_le_ker s h)

theorem real_smul (x y : ℤ) (e : ModN.mkQ 2 x = ModN.mkQ 2 y) (a : FieldBr ℝ) :
    x • a = y • a := by
  obtain ⟨z,hz⟩ := (mkQ_eq_iff _ _ _).mp e
  apply sub_eq_zero.mp
  rw [← sub_smul, hz, smul_assoc, smul_comm, real_two_smul, smul_zero]

end Brauer

namespace Adelic

variable (p : X ⟶ Spec (.of k)) [IsProper p]

def localClass (v : Place k) : ZeroCycle (localScheme p v) →+ Local p v :=
  (quotient p v).comp (CH0.mk (over p v))

theorem localClass_surjective (v : Place k) : Function.Surjective (localClass p v) := by
  cases v with
  | finite v => exact CH0.mk_surjective _
  | real v h => exact CH0.ModNorm.surjective ℂ _
  | complex v h => exact fun x => ⟨0, @Subsingleton.elim CH0.ComplexModified.{0} inferInstance _ _⟩

def modifiedEval : ∀ (v : Place k), LineAgreement v.FieldAt →
    Local p v →+ Br (localScheme p v) →+ FieldBr v.FieldAt
  | .finite v, hv => chowEval (over p (.finite v)) hv
  | .real v h, hv => realEval (over p (.real v h)) hv
  | .complex _ _, _ => 0

theorem modifiedEval_cycle (v : Place k) (h : LineAgreement v.FieldAt)
    (z : ZeroCycle (localScheme p v)) :
    modifiedEval p v h (localClass p v z) = eval (over p v) z := by
  cases v with
  | finite | real => rfl
  | complex v h =>
    apply AddMonoidHom.ext
    intro b
    exact (fieldBr_subsingleton ℂ).elim _ _

theorem modifiedEval_constant (v : Place k) (h : LineAgreement v.FieldAt)
    (x : Local p v) (d : ℤ) (hd : (degrees p).Lifts v x d) (a : FieldBr v.FieldAt) :
    modifiedEval p v h x (brauerPullback (over p v) a) = d • a := by
  obtain ⟨z,rfl⟩ := localClass_surjective p v x
  rw [modifiedEval_cycle, eval_constant]
  cases v with
  | finite v =>
    have e : ZeroCycle.degree (over p (.finite v)) z = d := hd.1 trivial
    rw [e]
  | real v hv =>
    have e : ModN.mkQ 2 (ZeroCycle.degree (over p (.real v hv)) z) = ModN.mkQ 2 d := hd.2 trivial
    exact real_smul _ _ e a
  | complex v hv => exact (fieldBr_subsingleton ℂ).elim _ _

variable (v : Place k) (h : LineAgreement v.FieldAt)

/-- Pairing of a modified local class with a global Brauer class. -/
def localEval : Local p v →+ Br X →+ FieldBr v.FieldAt :=
  (AddMonoidHom.compHom.flip (brauerPullback (projection v.FieldAt p))).comp
    (modifiedEval p v h)

theorem localEval_cycle (z : ZeroCycle (localScheme p v)) (b : Br X) :
    localEval p v h (localClass p v z) b =
      eval (over p v) z (brauerPullback (projection v.FieldAt p) b) := by
  change modifiedEval p v h (localClass p v z) _ = _
  rw [modifiedEval_cycle]

theorem localEval_cycleLoc (z : ZeroCycle X) (b : Br X) :
    localEval p v h (cycleLoc p v z) b =
      brauerPullback (toBase k v.FieldAt) (eval p z b) := by
  change localEval p v h (localClass p v (baseChange v.FieldAt p z)) b = _
  rw [localEval_cycle]
  exact eval_baseChange v.FieldAt p z b

theorem localEval_constant (x : Local p v) (d : ℤ)
    (hd : (degrees p).Lifts v x d) (a : FieldBr k) :
    localEval p v h x (brauerPullback p a) =
      d • brauerPullback (toBase k v.FieldAt) a := by
  change modifiedEval p v h x (brauerPullback (projection v.FieldAt p) (brauerPullback p a)) = _
  rw [← AddMonoidHom.comp_apply (brauerPullback (projection v.FieldAt p)),
    ← brauerPullback_comp, projection, pullback.condition, brauerPullback_comp,
    AddMonoidHom.comp_apply, modifiedEval_constant p v h x d hd]

theorem localEval_target (t : Points p) (b : Br X) :
    localEval p v h (targets p t v) b =
      brauerPullback ((t v).val ≫ projection v.FieldAt p) b := by
  haveI := LocallyOfFiniteType.jacobsonSpace (over p v)
  haveI : LocallyOfFiniteType ((t v).val ≫ over p v) := by rw [(t v).property]; infer_instance
  haveI := locallyOfFiniteType_of_comp (t v).val (over p v)
  change localEval p v h (localClass p v (ofFieldPoint (t v).val)) b = _
  rw [localEval_cycle, eval_section _ _ (t v).property, brauerPullback_comp]
  rfl

end Adelic
end
end ConjectureE
