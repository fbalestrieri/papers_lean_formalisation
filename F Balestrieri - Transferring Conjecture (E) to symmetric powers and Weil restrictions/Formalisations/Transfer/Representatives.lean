import ConjectureE.Adelic.PrimeCriterion
import ConjectureE.Core.LocalRepresentatives

/-!
# Constant classes and representatives (Lemma 2.2, Proposition 3.1)

Orthogonality to constants gives a common profinite degree. At each
real place this fixes only the parity of the degree. For each modulus
we choose cycle representatives of a common integral degree.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [IsProper p]

/-- Conjecture 1.1, with exactness at the middle term of the completed complex. -/
def ConjectureEExact : Prop :=
  (completedBrauerManin p).ker = (diagonal p).range

theorem exact_iff_lifting : ConjectureEExact p ↔ LiftingAssertion p := by
  rw [ConjectureEExact, ← AddMonoidHom.exact_iff, lifting_iff_exact]

/-- The paper's adelic cycles of a fixed integer degree orthogonal to Br(X).
The degree condition is on cycles before taking any quotient at infinity. -/
def OrthogonalCycles (d : ℤ) (z : ∀ v, ZeroCycle (localScheme p v)) : Prop :=
  (∀ v, degree (Adelic.over p v) (z v) = d) ∧ cycleClasses p z ∈ ordinaryKernel p

variable [Nonempty X]

/-- Lemma 2.2. The common completed degree is an element of the profinite
completion of the integers, with only its parity prescribed at real places. -/
theorem lemma_2_2 (u : ∀ v, ModCompletion (Local p v)) :
    (∀ b ∈ Br₀ p, completedBrauerManin p u b = 0) ↔ (degrees p).CommonHat u :=
  constants_iff Brauer.torsion (invariant p local_line (canonical k))
    (finite_invariant p local_line (canonical k) (finite_evaluation p)) (brauerPullback p)
    (field_sequence p) (invariant_constant p local_line (canonical k)) (reference p) u

/-- An orthogonal family of ordinary modified classes has cycle
representatives of one and the same degree, including at infinity. -/
theorem cycles_of_kernel (x : ∀ v, Local p v) (hx : x ∈ ordinaryKernel p) :
    ∃ (d : ℤ) (z : ∀ v, ZeroCycle (localScheme p v)),
      OrthogonalCycles p d z ∧ cycleClasses p z = x := by
  obtain ⟨d,hd⟩ := kernel_common p local_line (canonical k)
    (finite_evaluation p) (field_sequence p) x hx
  choose z hz hz' using fun v => representative p v (x v) d (hd v)
  have he : cycleClasses p z = x := funext hz
  exact ⟨d,z,⟨hz',he.symm ▸ hx⟩,he⟩

/-- Proposition 3.1. Finiteness is needed only over the ground field.
All places are matched at once at the given level. -/
theorem proposition_3_1 [Finite (ModuloConstants p)] (N : ℕ+)
    (u : ∀ v, ModCompletion (Local p v)) (hu : completedBrauerManin p u = 0) :
    ∃ (d : ℤ) (z : ∀ v, ZeroCycle (localScheme p v)), OrthogonalCycles p d z ∧
      ∀ v, ModN.mkQ N.val (localClass p v (z v)) = (u v).val N := by
  haveI : Finite (Br X ⧸ Br₀ p) := inferInstanceAs (Finite (ModuloConstants p))
  obtain ⟨e,he,bound⟩ := even_bound Brauer.torsion (Br₀ p)
  obtain ⟨x,hx,rep⟩ := orthogonal_reps Brauer.torsion (invariant p local_line (canonical k))
    (finite_invariant p local_line (canonical k) (finite_evaluation p))
    (degrees p) (Br₀ p) (lemma_2_2 p) (reference p) he bound u hu N
  obtain ⟨d,z,hz,h⟩ := cycles_of_kernel p x hx
  exact ⟨d,z,hz,fun v => (congrArg (ModN.mkQ N.val) (congrFun h v)).trans (rep v)⟩

end
end ConjectureE.Transfer
