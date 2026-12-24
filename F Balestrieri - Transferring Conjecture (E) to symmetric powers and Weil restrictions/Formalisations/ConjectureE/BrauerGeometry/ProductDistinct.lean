import ConjectureE.BrauerGeometry.ProductOrdered

/-! # The open of pairwise distinct coordinates -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal EtaleScheme SheafLift
variable {k ι : Type} [Field k] {X V T U Y Z : Scheme.{0}}
    {p : X ⟶ space k} {s : T ⟶ space k} {π : ι → (T ⟶ X)}
    {t : space k ⟶ T} {x : space k ⟶ X}

/-- Distinctness is tested on all field-valued points. The indices
order the factors of the power. -/
def Distinct (j : U ⟶ T) [IsOpenImmersion j] (π : ι → (T ⟶ X)) : Prop :=
  ∀ (K : Type) [Field K] (x : space K ⟶ T),
    Set.range x ⊆ Set.range j ↔ Function.Injective (fun i => x ≫ π i)

end
end ConjectureE.BrauerGeometry.Ordered
