import ConjectureE.Core.LocalRepresentatives

/-! # Local effectivity and the degree criterion outside a finite set -/

open AlgebraicGeometry CategoryTheory NumberField
namespace ConjectureE.Adelic
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [IsProper p]

/-- Outside a finite set, local points exist and degree is injective modulo `n`. -/
def GoodOutside (n : ℕ) : Prop :=
  ∃ S : Set (Place k), S.Finite ∧ ∀ v ∉ S, ∃ hv : v.isFin,
    (∃ x : Spec (.of v.FieldAt) ⟶ localScheme p v, x ≫ over p v = 𝟙 _) ∧
    Function.Injective (reduceMap (dvd_refl n) (deg p v hv))

abbrev LocalEffective (v : Place k) := ↥(effective (localScheme p v))

end
end ConjectureE.Adelic
