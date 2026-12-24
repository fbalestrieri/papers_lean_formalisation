import ConjectureE.ComparisonTheory.Specialise
import ConjectureE.ComparisonTheory.Representative

/-! # Complex base change for degree-two Kummer cohomology -/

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

open ProjectiveSpace SheafLift Infinitesimal SheafLift.Spread
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.KummerSequence
open Topology
open scoped unitInterval
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

variable {p : X ⟶ space k} {s : Spec CField ⟶ space k} {i : Y ⟶ X}

/-- Only injectivity of Betti comparison on the complex fibre is
needed. The given geometric point may be transcendental over k. -/
theorem bijective_complex [Smooth p] [IsSeparated p] [QuasiCompact p]
    (h : IsPullback i q p s) (hn : 0 < n) (eff : Effaceable q n 1) :
    Function.Bijective (rootsPullback i n 2) := by
  refine ⟨Spread.injective h hn,?_⟩
  haveI : Smooth q := MorphismProperty.of_isPullback h inferInstance
  haveI : IsSeparated q := MorphismProperty.of_isPullback h inferInstance
  haveI : QuasiCompact q := MorphismProperty.of_isPullback h inferInstance
  haveI : NeZero n := ⟨hn.ne'⟩
  intro x
  obtain ⟨F,hF,a,ha⟩ := smooth_model h (representative h hn x)
  obtain ⟨t,ht⟩ := Spread.rational F.down
  exact ⟨_,(specialise h eff F t ht a).symm.trans ha⟩

end
end ConjectureE.ComparisonTheory
