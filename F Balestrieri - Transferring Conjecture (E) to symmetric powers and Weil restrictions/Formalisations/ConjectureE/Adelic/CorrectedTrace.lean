import ConjectureE.Adelic.FlatDiagram

/-! # Generation of Brauer classes modulo constants by trace

For a finite flat diagram, compose the trace with the quotient by
constant classes on the target. Surjectivity means that it suffices to
test trace classes once the contribution of constants is known.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Adelic
open ZeroCycle Brauer Lifting
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] [NumberField k] {X V : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (h : ∀ v : Place k, LineAgreement v.FieldAt)
    (i : LocalInvariants k) (hs : FiniteEvaluation p)
    (seq : FieldSequence (degrees p) (fieldInvariant i))
    (inj : ∀ v, Function.Injective (i v))

namespace FlatDiagram

variable {p} {s : V ⟶ Spec (.of k)} [IsProper s] (D : FlatDiagram s p)

/-- The surjectivity part of the symmetric power comparison. -/
def Generates : Prop := Function.Surjective ((modConstants s).comp D.trace)

end FlatDiagram
end
end ConjectureE.Adelic
