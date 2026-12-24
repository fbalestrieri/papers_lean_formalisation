import ConjectureEGeometry.BrauerConfigurationNorm
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Closed points above a closed point under a finite morphism

The closed points mapping to a prescribed point form a finite set because they
inject into the corresponding fibre.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureEGeometry.Incidence
open ZeroCycles
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable Ideal.Quotient.field
variable {I U : Scheme.{u}} (p : I ⟶ U) [IsFinite p]
abbrev closedAbove (x : ClosedPoint U) := {y : ClosedPoint I // imagePoint p y = x}

instance closedAboveFinite (x : ClosedPoint U) : Finite (closedAbove p x) := by
  letI : Finite (p ⁻¹' ({x.val} : Set U)) := p.finite_preimage_singleton _
  let f (z : closedAbove p x) : p ⁻¹' ({x.val} : Set U) := ⟨z.val.val,congrArg Subtype.val z.property⟩
  apply Finite.of_injective f
  intro a b h
  have he : a.val.val = b.val.val := congrArg (fun t : p ⁻¹' ({x.val} : Set U) => t.val) h
  exact Subtype.ext (Subtype.ext he)

end
end ConjectureEGeometry.Incidence
