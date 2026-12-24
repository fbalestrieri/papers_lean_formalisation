import ConjectureE.GeometricCohomology.DeRham.ProjectiveAtlas
import ConjectureE.GeometricCohomology.DeRham.IndependenceLift

/-! # Transition functions for normalized homogeneous lifts -/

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
open DeRham.Projective

def scale (x y : Projective n) (z : V n) : ℂ :=
  lift y ((atlas n).transition x y z) (index x)

variable {x y : Projective n} {z : V n}

theorem scale_eq (hy : (atlas n).chart x z ∈ ((atlas n).chart y).target) :
    lift y ((atlas n).transition x y z) = scale x y z • lift x z := by
  have he : parameter (index x) z = parameter (index y) ((atlas n).transition x y z) :=
    ((atlas n).change_chart hy).symm
  exact funext ((parameter_eq_iff ..).mp he)

theorem scale_nonzero (hy : (atlas n).chart x z ∈ ((atlas n).chart y).target) :
    scale x y z ≠ 0 := by
  intro h
  exact lift_ne_zero y _ ((scale_eq hy).trans (by rw [h,zero_smul]))

theorem scale_smooth (hx : z ∈ ((atlas n).chart x).source)
    (hy : (atlas n).chart x z ∈ ((atlas n).chart y).target) :
    ContDiffAt ℝ ∞ (scale x y) z :=
  (ContinuousLinearMap.proj (index x) : (V (n+1)) →L[ℝ] ℂ).contDiff.contDiffAt.comp z
    ((lift_smooth y _).comp z ((atlas n).smooth x y z hx hy))

theorem scale_near (hx : z ∈ ((atlas n).chart x).source)
    (hy : (atlas n).chart x z ∈ ((atlas n).chart y).target) :
    lift y ∘ (atlas n).transition x y =ᶠ[𝓝 z] scale x y • lift x := by
  filter_upwards [(((atlas n).chart x).continuousAt hx).tendsto.eventually
    (((atlas n).chart y).open_target.eventually_mem hy)] with v hv using scale_eq hv

theorem pull_twice {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {u : E}
    (hf : ContDiffAt ℝ ∞ f u) (hg : ContDiffAt ℝ ∞ g (f u)) (w : G → Alt G m) :
    pull f (pull g w) u = pull (g ∘ f) w u := by
  rw [pull,pull,pull,fderiv_comp _ (hg.differentiableAt (by simp))
    (hf.differentiableAt (by simp))]
  rfl

theorem curvature_overlap (hx : z ∈ ((atlas n).chart x).source)
    (hy : (atlas n).chart x z ∈ ((atlas n).chart y).target) :
    pull ((atlas n).transition x y) (pull (lift y) curvature) z = pull (lift x) curvature z := by
  rw [pull_twice ((atlas n).smooth x y z hx hy) (lift_smooth y _)]
  exact curvature_change (lift_smooth x z) (scale_smooth hx hy)
    (lift_ne_zero x z) (scale_nonzero hy) (scale_near hx hy)

end Polarization
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
