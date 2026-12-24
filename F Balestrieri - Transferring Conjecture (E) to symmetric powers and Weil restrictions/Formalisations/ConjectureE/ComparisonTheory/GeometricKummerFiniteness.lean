import ConjectureE.ComparisonTheory.EffacementTheorem
import ConjectureE.ComparisonTheory.ComplexChange
import ConjectureE.ComparisonTheory.GeometricFinite

/-! # Kummer comparison in degrees at most two and finiteness of geometric H² -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ComplexPoints

namespace ConjectureE.ComparisonTheory
open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.Cohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 760000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n r : ℕ}

open ProjectiveSpace SheafLift Infinitesimal
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.KummerSequence
open ConjectureEGeometry.ZeroCycles
open Adelic ZeroCycle GeometricCohomology.Jet EtaleScheme

/-- Finite-coefficient Betti comparison for smooth separated complex
schemes of finite type in degrees zero, one and two. -/
theorem betti_iso (p : X ⟶ Spec CField) [Smooth p] [IsSeparated p] [QuasiCompact p]
    (n k : ℕ) [NeZero n] (hk : k ≤ 2) : Function.Bijective (Comparison.betti p n k) :=
  Comparison.betti_bijective p n k ((effacement p (NeZero.pos n)).mono hk)

/-- Extending an algebraically closed ground field to the complex
numbers preserves H² of roots of unity, including for smooth opens. -/
theorem complex_change {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {p : X ⟶ space k} {s : Spec CField ⟶ space k} {i : Y ⟶ X}
    [Smooth p] [IsSeparated p] [QuasiCompact p] (h : IsPullback i q p s) (hn : 0 < n) :
    Function.Bijective (rootsPullback i n 2) := by
  haveI : Smooth q := MorphismProperty.of_isPullback h inferInstance
  exact bijective_complex h hn ((effacement q hn).mono (by decide))

variable {k : Type} [Field k] [NumberField k]

theorem finite_geometric_h2 (p : X ⟶ space k) (hp : Variety p) (hn : 0 < n) :
    Finite (GeometricH2 p n) :=
  geometric_finite p hp hn fun f hf => by
    haveI := hf.smooth
    exact (effacement f hn).mono (by decide)

end
end ConjectureE.ComparisonTheory
