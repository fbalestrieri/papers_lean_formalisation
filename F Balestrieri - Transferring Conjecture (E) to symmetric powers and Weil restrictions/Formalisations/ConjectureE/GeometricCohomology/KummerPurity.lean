import ConjectureE.GeometricCohomology.KummerKernel
import ConjectureE.GeometricCohomology.DivisorDimension

/-! # Purity in degree two for the sheaf of roots of unity -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Purity
open SliceTest
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace Divisor
variable {k : Type} [Field k] [CharZero k]

/-- The complement of a closed set of dimension at most d in a
smooth integral variety of dimension d+2 meets every prime divisor
in its generic point. -/
theorem codimension_open [IsIntegral Y] [NoetherianSpace Y] (p : Y ⟶ space k) [Smooth p]
    (j : X ⟶ Y) [IsOpenImmersion j] {l : ℕ}
    (hd : topologicalKrullDim Y = ↑(l+1+1))
    (hz : topologicalKrullDim ((Set.range j)ᶜ : Set Y) ≤ l)
    (t : Y) (ht : CodimOne t) : t ∈ Set.range j := by
  by_contra he
  have H := codimension_one p j.isOpenMap.isOpen_range.isClosed_compl ht he
  rw [hd] at H
  exact Nat.not_succ_le_self (l+1) (by exact_mod_cast (H.trans (add_le_add_left hz 1)))

/-- Degree-two purity for positive Kummer coefficients. The proof
uses only the trace for finite flat morphisms, affine-line invariance,
and gluing on opens in the small étale site. -/
theorem kummer_bijective [IsAlgClosed k] [IsIntegral Y] [NoetherianSpace Y]
    (p : Y ⟶ space k) [Smooth p] (j : X ⟶ Y) [IsOpenImmersion j] [Nonempty X]
    {l : ℕ} (hd : topologicalKrullDim Y = ↑(l+1+1))
    (hz : topologicalKrullDim ((Set.range j)ᶜ : Set Y) ≤ l)
    (hn : 0 < n) : Function.Bijective (rootsPullback j n 2) :=
  ⟨kummer_injective p j (codimension_open p j hd hz) hn, kummer_surjective p j hd hz hn⟩

/-- The same argument gives the corresponding restriction isomorphism
on H¹ of units. -/
theorem line_bijective [IsIntegral Y] [NoetherianSpace Y]
    (p : Y ⟶ space k) [Smooth p] (j : X ⟶ Y) [IsOpenImmersion j] [Nonempty X]
    {l : ℕ} (hd : topologicalKrullDim Y = ↑(l+1+1))
    (hz : topologicalKrullDim ((Set.range j)ᶜ : Set Y) ≤ l) :
    Function.Bijective (cohomologicalPullback j 1) := by
  haveI : ∀ t : Y, UniqueFactorizationMonoid (Y.presheaf.stalk t) :=
    Projection.factorial_stalk p
  exact ⟨line_injective j (codimension_open p j hd hz), line_surjective j⟩

end
end ConjectureE.SheafLift.Purity
