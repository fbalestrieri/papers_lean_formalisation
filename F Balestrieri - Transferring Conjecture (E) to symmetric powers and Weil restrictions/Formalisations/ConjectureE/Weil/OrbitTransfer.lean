import ConjectureE.Weil.EmbeddingAction
import ConjectureE.SheafLift.LargerCoefficients

/-! # Arithmetic transfer for an orbit of geometric factors -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Weil
open SheafLift SheafLift.Third SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open scoped TensorProduct
variable {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω] [Algebra k K] [Algebra k L]

variable [Algebra k Ω] {R X : Scheme.{0}} (s : R ⟶ space k) (p : X ⟶ space K)
    (f : scalarExtension K s ⟶ X) (hf : f ≫ p = extensionStructure K s)
    (a : K →ₐ[k] Ω) {n m : ℕ}

theorem increase_sum {I : Type} [Fintype I] (e : n ∣ m) (x : I → H X n 2) :
    increase e (∑ i, x i) = ∑ i, increase e (x i) :=
  map_sum (Ext.postcomp (Ext.mk₀ (larger X e)) (integers X) (show 2 + 0 = 2 from rfl))
    x Finset.univ

end
end ConjectureE.Weil
