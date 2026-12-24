import ConjectureE.Core.RationalChow

/-! # The underlying scheme point of a rational point -/

open AlgebraicGeometry CategoryTheory
namespace ConjectureE.RationalPoint
noncomputable section

variable {X : Scheme.{0}} {k : Type} [Field k] {p : X ⟶ Spec (.of k)}

def centre (w : RationalPoint p) : X := w.val (IsLocalRing.closedPoint k)

end
end ConjectureE.RationalPoint
