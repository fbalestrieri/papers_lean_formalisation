import ConjectureE.Weil.WeilAdelic
import ConjectureE.FinitePlaces.FiniteTensor

/-! # A finite place of a number field lies above its restriction to ℚ -/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry ZeroCycles
namespace ConjectureE.Weil
open Adelic FinitePlaces
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] rationalScalars

variable {K : Type} [Field K] [NumberField K]
    {R X : Scheme.{0}} (p : R ⟶ Spec (.of ℚ)) (q : X ⟶ Spec (.of K))
    [IsProper p] [IsProper q] (ε : scalarExtension K p ⟶ X) [IsProper ε]
    (hε : ε ≫ q = extensionStructure K p)

abbrev aboveOwn (w : FinitePlace K) : Above K (below ℚ w) := ⟨w, below_over w⟩

end
end ConjectureE.Weil
