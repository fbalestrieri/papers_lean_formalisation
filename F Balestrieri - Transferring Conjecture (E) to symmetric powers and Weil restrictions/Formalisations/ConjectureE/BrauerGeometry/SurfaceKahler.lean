import ConjectureE.BrauerGeometry.SurfaceDual
import ConjectureE.GeometricCohomology.Jets.SmoothMultiplier
import ConjectureE.GeometricCohomology.Jets.WedgeMultiplier
import ConjectureE.GeometricCohomology.DeRham.Holomorphic

/-! # Kähler structures and the quarter turn on one-forms -/

namespace ConjectureE.BrauerGeometry.Surface
noncomputable section

open GeometricCohomology GeometricCohomology.Jet.Smoothing GeometricCohomology.DeRham TopologicalSpace Module
open scoped ComplexConjugate ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

local notation "V" => Fin 2 → ℂ
local notation "J" => Complex.I
local notation "A" n:arg => Alt (V) n
attribute [local instance] formGroup altGroup altSpace

structure Structure {X : TopCat.{0}} (a : Atlas (V) X) (w : Form a ⊤ 2) : Prop where
  closed : d a ⊤ 2 w = 0
  holomorphic : a.Holomorphic
  invariant : ∀ x u v, w.val x ![J • u,J • v] = w.val x ![u,v]
  positive : ∀ x u, u ≠ 0 → 0 < w.val x ![u,J • u]

variable {n m k : ℕ} {X : TopCat.{0}} {a : Atlas (V) X} {w : Form a ⊤ 2}
    (h : Structure a w) {x y : X} {z : V}

variable {L : (V) →L[ℝ] (V)}

theorem comp_two (L : (V) →L[ℝ] (V)) (u : A 2) (x y : V) :
    u.compContinuousLinearMap L ![x,y] = u ![L x,L y] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem twist_pull (h : ∀ x, L (J • x) = J • L x) (u : A n) :
    (twist n u).compContinuousLinearMap L = twist n (u.compContinuousLinearMap L) := by
  ext x
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,twist_apply,
    twist_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg u (funext fun i => (h _).symm)

namespace Structure

include h in
theorem linear (hz : z ∈ (a.chart x).source) (hy : a.chart x z ∈ (a.chart y).target)
    (u : V) :
    fderiv ℝ (a.transition x y) z (J • u) = J • fderiv ℝ (a.transition x y) z u := by
  rw [(h.holomorphic x y z hz hy).fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ (a.transition x y) z) J u

theorem derivative_injective (hz : z ∈ (a.chart x).source)
    (hy : a.chart x z ∈ (a.chart y).target) :
    Function.Injective (fderiv ℝ (a.transition x y) z) := by
  have he := a.transition_derivative hz hy ((a.chart x).map_source hz)
  rw [(a.transition_refl x z hz).fderiv_eq,fderiv_id] at he
  intro u v huv
  have hh := congrArg (fderiv ℝ (a.transition y x) (a.transition x y z)) huv
  change ((fderiv ℝ (a.transition y x) (a.transition x y z)).comp
      (fderiv ℝ (a.transition x y) z)) u =
    ((fderiv ℝ (a.transition y x) (a.transition x y z)).comp
      (fderiv ℝ (a.transition x y) z)) v at hh
  rw [← he] at hh
  exact hh

include h in
theorem chart_invariant (hz : z ∈ (a.chart x).source) (u v : V) :
    a.inChart w.val x z ![J • u,J • v] = a.inChart w.val x z ![u,v] := by
  rw [Atlas.inChart,comp_two,comp_two,h.linear hz (a.mem _),h.linear hz (a.mem _),h.invariant]

include h in
theorem chart_positive (hz : z ∈ (a.chart x).source) (u : V) (hu : u ≠ 0) :
    0 < a.inChart w.val x z ![u,J • u] := by
  rw [Atlas.inChart,comp_two,h.linear hz (a.mem _)]
  exact h.positive _ _ (fun he => hu (derivative_injective hz (a.mem _)
    (he.trans (map_zero _).symm)))

def spin (n : ℕ) : Multiplier a n n :=
  Multiplier.ofCoeff (fun _ _ => twist n) (fun _ _ _ => contDiffAt_const)
    (fun _ _ hz _ => twist_pull (h.linear hz (a.mem _)) _)

theorem spin_apply (u : Form a ⊤ n) (x : X) :
    ((h.spin n).act u).val x = twist n (u.val x) := rfl

theorem spin_chart (u : Form a ⊤ n) (hz : z ∈ (a.chart x).source) :
    a.inChart ((h.spin n).act u).val x z = twist n (a.inChart u.val x z) :=
  (h.spin n).equation u _ _ hz

theorem spin_sq (u : Form a ⊤ 1) : (h.spin 1).act ((h.spin 1).act u) = -u := by
  apply Subtype.ext
  funext x
  exact twist_sq (u.val x)

def starOperator : Multiplier a 1 3 where
  act := (leftWedge w (n := 1) rfl).act.comp (-(h.spin 1).act)
  coeff := fun x z => dual (a.inChart w.val x z)
  smooth := by
    intro x z hz
    exact ((Alt.wedgeMap (V) 2 1 3 rfl).contDiff.comp_contDiffAt z
      (Form.smooth w x hz trivial)).clm_comp contDiffAt_const
  equation := by
    intro u x z hz
    change a.inChart ((leftWedge w rfl).act (-(h.spin 1).act u)).val x z =
      dual (a.inChart w.val x z) (a.inChart u.val x z)
    rw [(leftWedge w rfl).equation _ _ _ hz,← map_neg,h.spin_chart _ hz]
    rfl

theorem star_apply (u : Form a ⊤ 1) :
    h.starOperator.act u = wedgeAt 3 w (-(h.spin 1).act u) := rfl

theorem star_positive : Positive h.starOperator (complexBasis 2) rfl := by
  constructor
  · intro x
    exact dual_comm _ (h.chart_invariant (a.centre_mem x))
      (h.chart_positive (a.centre_mem x))
  intro x z hz
  exact dual_pos _ (h.chart_invariant hz) (h.chart_positive hz)

end Structure

end
end ConjectureE.BrauerGeometry.Surface
