import ConjectureE.Weil.ConjugateProjections

/-! # Simultaneous descent along an orbit of embeddings -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Weil
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 450000
set_option maxRecDepth 3500

open scoped TensorProduct
variable {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω] [Algebra k K] [Algebra k L]

variable [Algebra k Ω] {R X : Scheme.{0}} (s : R ⟶ space k) (p : X ⟶ space K)
    (f : scalarExtension K s ⟶ X) (hf : f ≫ p = extensionStructure K s)
    (a : K →ₐ[k] Ω) {n m : ℕ}

abbrev OrbitClasses (Ω : Type) [Field Ω] [Algebra k Ω] (n : ℕ) :=
  ∀ a : K →ₐ[k] Ω, H (factorSpace p a) n 2

def Compatible (u : OrbitClasses (k := k) p Ω n) : Prop :=
  ∀ (a b : K →ₐ[k] Ω) (g : Gal(Ω/k)) (h : g.toAlgHom.comp a = b),
    rootsPullback (conjugateArrow p a b g h) n 2 (u a) = u b

end
end ConjectureE.Weil
