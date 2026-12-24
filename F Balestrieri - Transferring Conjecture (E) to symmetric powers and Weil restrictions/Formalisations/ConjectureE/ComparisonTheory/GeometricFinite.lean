import ConjectureE.ComparisonTheory.KummerInjection
import ConjectureE.ComparisonTheory.ComparisonMap
import ConjectureE.ComparisonTheory.FiniteBetti

/-! # Finiteness of geometric degree-two Kummer cohomology by comparison -/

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
open Adelic ZeroCycle

variable {k : Type} [Field k] [NumberField k]

/-- Only the degree-one case of analytic effacement is needed to
prove finiteness, since the comparison in degree two need only be
injective. -/
theorem geometric_finite (p : X ⟶ space k) (hp : Variety p) (hn : 0 < n)
    (eff : ∀ {Z : Scheme.{0}} (f : Z ⟶ Spec CField), Variety f → Effaceable f n 1) :
    Finite (GeometricH2 p n) := by
  let L := AlgebraicClosure k
  let a : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let b := spec (algebraMap k L)
  let r := pullback.snd p b
  let u := spec a.toRingHom
  have hr : Variety r := variety_extension p hp b
  haveI := hr.proper r
  let d := pullback.snd r u
  have hd : Variety d := variety_extension r hr u
  haveI := hd.smooth
  haveI := hd.proper d
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI := finite_betti hd hn
  exact Finite.of_injective _ ((Comparison.betti_injective d n 2 (eff d hd)).comp
    (Spread.injective (.of_hasPullback r u) hn))

end
end ConjectureE.ComparisonTheory
