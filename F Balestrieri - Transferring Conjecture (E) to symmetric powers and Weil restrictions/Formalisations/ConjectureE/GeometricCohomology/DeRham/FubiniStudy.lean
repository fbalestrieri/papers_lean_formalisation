import ConjectureE.GeometricCohomology.DeRham.ProjectiveTransition

/-! # The Fubini–Study form on complex projective space -/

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

def raw (x : Projective n) : Alt (V n) 2 :=
  pull (lift x) curvature ((atlas n).centre x)

variable {x : Projective n} {z : V n}

theorem in_chart (hx : z ∈ ((atlas n).chart x).source) :
    (atlas n).inChart raw x z = pull (lift x) curvature z :=
  curvature_overlap hx ((atlas n).mem _)

theorem in_chart_near (hx : z ∈ ((atlas n).chart x).source) :
    (atlas n).inChart raw x =ᶠ[𝓝 z] pull (lift x) curvature :=
  ((((atlas n).chart x).open_source.eventually_mem hx)).mono fun _ hv => in_chart hv

def form (n : ℕ) : Form (atlas n) ⊤ 2 := by
  refine ⟨raw,(fun x h => False.elim (h trivial)),fun x z hx _ => ?_⟩
  have H := smooth_ext (primitive_smooth (lift_ne_zero x z))
  exact (smooth_pull H (lift_smooth x z)).congr_of_eventuallyEq (in_chart_near hx)

theorem closed (n : ℕ) : d (atlas n) ⊤ 2 (form n) = 0 := by
  apply Form.ext
  intro x hx
  rw [d_apply _ hx]
  change extDeriv ((atlas n).inChart raw x) ((atlas n).centre x) = 0
  rw [(in_chart_near ((atlas n).centre_mem x)).extDeriv_eq,curvature,
    differentiate_pull (smooth_ext (primitive_smooth (lift_ne_zero x _))) (lift_smooth x _)]
  ext v
  simp [pull,extDeriv_extDeriv_apply (primitive_smooth (lift_ne_zero x _)) smooth_two]

theorem complex_derivative (x : Projective n) (z u : V n) :
    fderiv ℝ (lift x) z (Complex.I • u) = Complex.I • fderiv ℝ (lift x) z u := by
  rw [((lift_analytic x z).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (lift x) z) Complex.I u

theorem form_apply (x : Projective n) (u v : V n) :
    (form n).val x ![u,v] =
      curvature (lift x ((atlas n).centre x))
        ![fderiv ℝ (lift x) ((atlas n).centre x) u,fderiv ℝ (lift x) ((atlas n).centre x) v] := by
  change raw x ![u,v] = _
  rw [raw,pull,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem invariant (x : Projective n) (u v : V n) :
    (form n).val x ![Complex.I • u,Complex.I • v] = (form n).val x ![u,v] := by
  rw [form_apply,form_apply,complex_derivative,complex_derivative,
    curvature_I (lift_ne_zero x _)]

theorem positive (x : Projective n) (u : V n) (hu : u ≠ 0) :
    0 < (form n).val x ![u,Complex.I • u] := by
  rw [form_apply,complex_derivative]
  exact curvature_pos (lift_ne_zero x _) (lift_transverse x _ hu)

end Polarization
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
