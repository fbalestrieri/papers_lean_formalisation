import ConjectureE.Core.LocalPairing
import ConjectureEGeometry.BrauerRepresentatives
import ConjectureE.Core.Localization

/-! # The completed Brauer–Manin map and the prime-by-prime lifting criterion

Assemble the map from specialization on the affine line, invariants on
the ground-field completions, and finite support at closed points. The
constant-class and reciprocity identities follow from the corresponding
identities on the ground field.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Adelic
open ZeroCycle Brauer Lifting
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [IsProper p]

abbrev LocalInvariants (k : Type) [Field k] [NumberField k] :=
  ∀ v : Place k, FieldBr v.FieldAt →+ QModZ

def fieldInvariant (i : LocalInvariants k) (v : Place k) : FieldBr k →+ QModZ :=
  (i v).comp (brauerPullback (toBase k v.FieldAt))

variable (h : ∀ v : Place k, LineAgreement v.FieldAt) (i : LocalInvariants k)

def invariant (v : Place k) : Local p v →+ Br X →+ QModZ :=
  (AddMonoidHom.compHom (i v)).comp (localEval p v (h v))

theorem invariant_constant (v : Place k) (x : Local p v) (d : ℤ)
    (hd : (degrees p).Lifts v x d) (a : FieldBr k) :
    invariant p h i v x (brauerPullback p a) = d • fieldInvariant i v a := by
  change i v (localEval p v (h v) x _) = _
  rw [localEval_constant _ _ _ _ d hd, map_zsmul]
  rfl

theorem invariant_cycleLoc (v : Place k) (z : ZeroCycle X) (b : Br X) :
    invariant p h i v (cycleLoc p v z) b = fieldInvariant i v (eval p z b) := by
  exact congrArg (i v) (localEval_cycleLoc p v (h v) z b)

/-- Finite support of evaluation before passing to quotients or applying
local invariants. -/
def FiniteEvaluation : Prop :=
  ∀ b : Br X, {v : Place k | ∃ x : ClosedPoint (localScheme p v),
    brauerPullback ((localScheme p v).fromSpecResidueField x.val ≫ projection v.FieldAt p) b ≠ 0}.Finite

theorem finite_invariant (hs : FiniteEvaluation p) (b : Br X) :
    {v | ∃ x, invariant p h i v x b ≠ 0}.Finite := by
  apply (hs b).subset
  rintro v ⟨x,hx⟩
  obtain ⟨z,rfl⟩ := localClass_surjective p v x
  by_contra hv
  change ¬ ∃ x : ClosedPoint (localScheme p v),
    brauerPullback ((localScheme p v).fromSpecResidueField x.val ≫ projection v.FieldAt p) b ≠ 0 at hv
  push Not at hv
  apply hx
  change i v (localEval p v (h v) (localClass p v z) b) = 0
  rw [localEval_cycle]
  suffices eval (over p v) z (brauerPullback (projection v.FieldAt p) b) = 0 by
    rw [this, map_zero]
  clear hx
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    change eval (over p v) (point x) _ = _
    have h₀ := hv x
    rw [brauerPullback_comp, AddMonoidHom.comp_apply] at h₀
    rw [eval_point, atClosedPoint, AddMonoidHom.comp_apply]
    erw [h₀, map_zero]
  | neg z hz => simp only [map_neg, AddMonoidHom.neg_apply, hz, neg_zero]
  | add z t hz ht => simp only [map_add, AddMonoidHom.add_apply, hz, ht, add_zero]

variable (hs : FiniteEvaluation p)

def brauerManin : (∀ v, ModCompletion (Local p v)) →+ Br X →+ QModZ :=
  sumPairing Brauer.torsion (invariant p h i) (finite_invariant p h i hs)

theorem brauerManin_targets (t : Points p) (b : Br X) :
    brauerManin p h i hs (residues (targets p t)) b =
      ∑ᶠ v, i v (brauerPullback ((t v).val ≫ projection v.FieldAt p) b) := by
  change ∑ᶠ v, i v (localEval p v (h v) (targets p t v) b) = _
  exact finsum_congr fun v => congrArg (i v) (localEval_target p v (h v) t b)

variable (seq : FieldSequence (degrees p) (fieldInvariant i))

include seq in
theorem reciprocity_cycle (z : ZeroCycle X) (b : Br X) :
    ∑ᶠ v, invariant p h i v (cycleLoc p v z) b = 0 := by
  simp only [invariant_cycleLoc]
  exact seq.reciprocity (eval p z b)

include seq in
theorem brauerManin_diagonal (a : ModCompletion (CH0 p)) :
    brauerManin p h i hs (diagonal p a) = 0 := by
  apply completed_reciprocity Brauer.torsion (invariant p h i)
    (finite_invariant p h i hs) (localization p)
  intro x b
  obtain ⟨z,rfl⟩ := CH0.mk_surjective p x
  exact reciprocity_cycle p h i seq z b

/-- Every orthogonal family of completed local classes has a global lift. -/
def LiftsOrthogonal : Prop :=
  ∀ u : ∀ v, ModCompletion (Local p v), (∀ b, brauerManin p h i hs u b = 0) →
    ∃ a : ModCompletion (CH0 p), diagonal p a = u

include seq in
theorem lifts_iff_exact :
    LiftsOrthogonal p h i hs ↔ Function.Exact (diagonal p) (brauerManin p h i hs) := by
  constructor
  · intro lifts
    apply Function.Exact.of_comp_of_mem_range (funext (brauerManin_diagonal p h i hs seq))
    intro u hu
    exact lifts u (fun b => DFunLike.congr_fun hu b)
  · intro exactBM u hu
    exact (exactBM u).mp (AddMonoidHom.ext hu)

include seq in
/-- The prime-by-prime lifting criterion for cohomological evaluation,
using specialization on the line, finite ramification and the ground-field
local invariant sequence. -/
theorem lifts_iff_prime [Nonempty X] [Finite (ModuloConstants p)] :
    LiftsOrthogonal p h i hs ↔ ∀ l : ℕ, Nat.Prime l →
      Approx (Pi.addMonoidHom (localization p)) (orthogonal (brauerManin p h i hs)) l := by
  rw [lifts_iff_exact p h i hs seq]
  haveI : Finite (Br X ⧸ (brauerPullback p).range) := inferInstanceAs (Finite (ModuloConstants p))
  exact prime_criterion p Brauer.torsion (invariant p h i) (finite_invariant p h i hs)
    (brauerPullback p) (respectsRelations p) seq (invariant_constant p h i)
    (reciprocity_cycle p h i seq)

end
end ConjectureE.Adelic
