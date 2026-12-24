import ConjectureE.GeometricCohomology.DeRham.Tangent

/-! # A smooth projective atlas with normalized homogeneous lifts -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open CategoryTheory.Limits Module

open Lefschetz.Analytic DeRham
open scoped ContDiff
variable {X Y : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField} {m n : ℕ}

open ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "V" n:arg => Fin n → ℂ

namespace Polarization

def index (x : Projective n) : Fin (n+1) := (parameter_cover x).choose

theorem member (x : Projective n) : x ∈ (parameterHomeo (index x)).target := by
  rw [parameterHomeo,IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact (parameter_cover x).choose_spec

def atlas (n : ℕ) : SmoothAtlas (projectiveStructure ℂ n) n where
  chart x := parameterHomeo (index x)
  mem := member
  smooth x y z hz hy := ((parameter_analytic (index x)).transition
    (parameter_analytic (index y)) z hz hy).contDiffAt.restrict_scalars ℝ

theorem compatible (n : ℕ) : CompatibleAtlas (atlas n) := fun x => parameter_analytic (index x)

def lift (x : Projective n) : (V n) → V (n+1) := GeometricCohomology.coordinates (index x)

theorem lift_ne_zero (x : Projective n) (z : V n) : lift x z ≠ 0 := by
  intro he
  have hm := congrFun he (index x)
  simp [lift] at hm

theorem lift_analytic (x : Projective n) (z : V n) : AnalyticAt ℂ (lift x) z := by
  refine AnalyticAt.pi (fun i => ?_)
  refine Fin.succAboveCases (index x) ?_ (fun j => ?_) i
  · simp only [lift,coordinates_self]
    exact analyticAt_const
  · simp only [lift,coordinates_other]
    exact (ContinuousLinearMap.proj j : (V n) →L[ℂ] ℂ).analyticAt z

theorem lift_smooth (x : Projective n) (z : V n) : ContDiffAt ℝ ∞ (lift x) z :=
  (lift_analytic x z).contDiffAt.restrict_scalars ℝ

theorem lift_transverse (x : Projective n) (z : V n) {u : V n} (hu : u ≠ 0)
    (c : ℂ) : fderiv ℝ (lift x) z u ≠ c • lift x z := by
  intro he
  have hd (i : Fin (n+1)) :
      fderiv ℝ (fun t => lift x t i) z u = c * lift x z i := by
    have H := (hasFDerivAt_apply (𝕜 := ℝ) i (lift x z)).comp z
      ((lift_smooth x z).differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ ((fun v : V (n+1) => v i) ∘ lift x) z u = _
    rw [H.fderiv]
    exact congrFun he i
  have hc := hd (index x)
  simp [lift] at hc
  apply hu
  funext i
  have hi := hd ((index x).succAbove i)
  simpa [lift,← hc,(hasFDerivAt_apply (𝕜 := ℝ) i z).fderiv] using hi

end Polarization
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
