import Transfer.PrimaryTests
import Transfer.Extensions
import Transfer.ExtensionsEvaluation

/-! # The finite local calculation of Proposition 3.2

The same auxiliary places work for the signed cycles, their effective
replacements, and arbitrary extensions of all omitted completions.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000

variable {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of F)) [IsProper p]

/-- Sum of local invariants of the Brauer evaluations at the places in T. -/
def localSum (T : Finset (Place F)) (c : ∀ v, ZeroCycle (localScheme p v))
    (b : Br Y) : QModZ :=
  ∑ v ∈ T, canonical F v (eval (Adelic.over p v) (c v)
    (brauerPullback (projection v.FieldAt p) b))

/-- The properties of the omitted places needed after extending F. -/
def GoodOutside (T : Finset (Place F)) (A : Set (Br Y)) : Prop :=
  ∀ v ∉ T, v.isFin ∧ Nonempty (RationalPoint (Adelic.over p v)) ∧
    ∀ b ∈ A, ∀ (L : Type) [Field L] [Algebra v.FieldAt L] [Module.Finite v.FieldAt L]
      (x : Spec (.of L) ⟶ localScheme p v), x ≫ Adelic.over p v = toBase v.FieldAt L →
        brauerPullback (x ≫ projection v.FieldAt p) b = 0

/-- Part (i) together with the vanishing of the finite sums in the proof
of part (ii), for the prescribed classes and modulus. -/
theorem prepare_cycles (hp : Variety p) (S : Set (Place F)) (hS : S.Finite)
    {d : ℤ} {z : ∀ v, ZeroCycle (localScheme p v)} (hz : OrthogonalCycles p d z)
    (y : ClosedPoint Y) (A : Set (Br Y)) (hA : A.Finite) (N : ℕ+)
    (kill : ∀ b ∈ A, N.val • b = 0) (lower : ℕ) :
    ∃ (T : Finset (Place F)) (q r : ℕ) (c : ∀ v, ZeroCycle (localScheme p v)),
      S ⊆ T ∧ GoodOutside p T A ∧ N.val ∣ q ∧ lower < r ∧
      (r : ℤ) = d + q * degree p (point y) ∧
      (∀ v ∈ T, c v ∈ effective _ ∧ degree (Adelic.over p v) (c v) = (r : ℤ) ∧
        ∃ w, c v - z v = N.val • w) ∧ (∀ b ∈ A, localSum p T c b = 0) := by
  classical
  let E (b : Br Y) := {v | ∃ x, invariant p local_line (canonical F) v x b ≠ 0}
  have hE (b : Br Y) (_ : b ∈ A) : (E b).Finite :=
    finite_invariant p local_line (canonical F) (finite_evaluation p) b
  obtain ⟨T,hT,hsub,hgood⟩ := lemma_2_3 p hp A hA _ (hS.union (hA.biUnion hE))
  obtain ⟨q,r,hq,hr,he,hc⟩ := proposition_3_2_i p T hT d z
    (fun v _ => hz.1 v) y N.pos lower
  choose c hd hm using hc
  let u (v : Place F) := if hv : v ∈ T then (c v hv).val else 0
  have H (v) (hv : v ∈ T) : u v = (c v hv).val := dif_pos hv
  refine ⟨hT.toFinset,q,r,u,fun v hv => hT.mem_toFinset.mpr (hsub (.inl hv)),
    fun v hv => hgood v (fun h => hv (hT.mem_toFinset.mpr h)),hq,hr,he,?_,?_⟩
  · intro v hv
    have h := hT.mem_toFinset.mp hv
    rw [H v h]
    exact ⟨(c v h).property,hd v h,hm v h⟩
  intro b hb
  let f (v) := invariant p local_line (canonical F) v (cycleClasses p z v) b
  have hf : ∑ᶠ v, f v = 0 := DFunLike.congr_fun ((mem_orthogonal_iff _ _).mp hz.2) b
  have hs : Function.support f ⊆ (↑hT.toFinset : Set (Place F)) :=
    fun v hv => hT.mem_toFinset.mpr (hsub (.inr (Set.mem_biUnion (t := E) hb ⟨_,hv⟩)))
  rw [finsum_eq_sum_of_support_subset f hs] at hf
  refine Eq.trans ?_ hf
  apply Finset.sum_congr rfl
  intro v hv
  have h := hT.mem_toFinset.mp hv
  change _ = canonical F v (localEval p v _ (localClass p v (z v)) b)
  rw [H v h,evaluation_congr p v b (kill b hb) (hm v h),localEval_cycle]

end
end ConjectureE.Transfer
