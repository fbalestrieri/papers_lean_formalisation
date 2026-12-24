import Transfer.DegreeOne

/-! # The hypothesis of Proposition 4.3

The finite prime set may depend on the modulus but must work for all
finite extensions. It is equivalent to test arbitrary finite sets of
places upstairs or all places over a finite set downstairs.
-/

open AlgebraicGeometry CategoryTheory NumberField
namespace ConjectureE.Transfer
open ZeroCycle Adelic Lifting
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000

variable {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of F)) [IsProper p]

/-- Approximation of primary-orthogonal adelic points at a fixed modulus. -/
def PointApproximationAt (n : ℕ+) (P : Finset ℕ) : Prop :=
  ∀ S : Set (Place F), S.Finite → ∀ t : Points p, PrimaryOrthogonal p P t →
    ∃ a : CH0 p, CH0.degree p a = 1 ∧ ∀ v ∈ S,
      ModN.mkQ n.val (CH0.scalarExtension v.FieldAt p a) =
        ModN.mkQ n.val (RationalPoint.cls (Adelic.over p v) (t v))

/-- The point approximation criterion, uniform in finite extensions. -/
def PrimaryPointApproximation : Prop :=
  ∀ n : ℕ+, ∃ P : Finset ℕ, (∀ l ∈ P, Nat.Prime l) ∧
    (∀ l : ℕ, Nat.Prime l → l ∣ n.val → l ∈ P) ∧
    ∀ (L : Type) [Field L] [NumberField L] [Algebra F L],
      PointApproximationAt (structureMap L p) n P

end
end ConjectureE.Transfer
