import ConjectureE.Weil.SplitTransfer

/-! # Compatibility of Kummer transfer with the Brauer trace -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Weil
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

open scoped TensorProduct
variable {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω] [Algebra k K] [Algebra k L]

variable [Algebra k Ω] {R X : Scheme.{0}} (s : R ⟶ space k) (p : X ⟶ space K)
    (f : scalarExtension K s ⟶ X) (hf : f ≫ p = extensionStructure K s)
    (a : K →ₐ[k] Ω) {n m : ℕ}

open Brauer
attribute [local instance] projection_lfp

theorem transferRoots_brauer [Module.Finite k K] (hn : 0 < n) (x : H X n 2) :
    kummerBrauer R n hn (transferRoots s f n x) = trace s f (kummerBrauer X n hn x) := by
  rw [trace,AddMonoidHom.comp_apply,kummerBrauer_natural]
  apply Subtype.ext
  exact tr_kummer (extensionProjection K s) (rootsPullback f n 2 x)

end
end ConjectureE.Weil
