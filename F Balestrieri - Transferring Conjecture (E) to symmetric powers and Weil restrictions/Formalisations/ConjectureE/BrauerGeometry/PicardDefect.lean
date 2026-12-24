import ConjectureE.BrauerGeometry.PicardOperator
import ConjectureE.BrauerGeometry.PicardAtlas
import ConjectureE.BrauerGeometry.SurfaceDecomposition

/-! # The global real obstruction attached to smooth local potentials -/

namespace ConjectureE.BrauerGeometry.Surface
noncomputable section

open GeometricCohomology GeometricCohomology.Jet.Smoothing GeometricCohomology.DeRham TopologicalSpace Module
open scoped ComplexConjugate ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

local notation "V" => Fin 2 → ℂ
local notation "A" n:arg => Alt (V) n
attribute [local instance] formGroup altGroup altSpace

open Filter Topology

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.ComplexPoints
open Jet.Analytification Lefschetz.Analytic Lefschetz.Cartan
open GeometricCohomology.Node.Cohomology

namespace Cover

variable {X : Scheme.{0}} {p : X ⟶ Spec CField}
    {a : SmoothAtlas p 2} {ι : Type} {U : ι → Set (Pt p)}
    {s : Set (Pt p)} {f : Pt p → ℂ}

/-- Local complex potentials whose differences are holomorphic. Each chart
of the atlas lies in a selected member of the cover. -/
structure Potentials (a : SmoothAtlas p 2) (U : ι → Set (Pt p)) where
  compatible : CompatibleAtlas a
  opened : ∀ i, IsOpen (U i)
  index : Pt p → ι
  subset : ∀ x, (a.chart x).target ⊆ U (index x)
  F : ι → Pt p → ℂ
  smooth : ∀ i, SmoothOn a (F i) (U i)
  hol : ∀ i j, Hol (arcs p) (F i - F j) (U i ∩ U j)

namespace Potentials

variable (P : Potentials a U) {i j : ι} {x : Pt p} {z : V}

abbrev loc (x : Pt p) := P.F (P.index x) ∘ a.chart x

theorem loc_smooth (hz : z ∈ (a.chart x).source) : ContDiffAt ℝ ∞ (P.loc x) z :=
  P.smooth (P.index x) _ _ hz (P.subset x ((a.chart x).map_source hz))

theorem agree (hz : z ∈ (a.chart x).source) (hi : a.chart x z ∈ U i)
    (hj : a.chart x z ∈ U j) :
    Operator.defect (P.F i ∘ a.chart x) z = Operator.defect (P.F j ∘ a.chart x) z := by
  apply sub_eq_zero.mp
  rw [← Operator.difference ((P.smooth i x z hz hi).differentiableAt (by simp))
    ((P.smooth j x z hz hj).differentiableAt (by simp))]
  exact Operator.vanishes (diff P.compatible ((P.opened i).inter (P.opened j)) (P.hol i j)
    x z hz ⟨hi,hj⟩)

def raw (x : Pt p) : A 1 := Operator.defect (P.loc x) (a.centre x)

theorem raw_chart (hz : z ∈ (a.chart x).source) :
    a.inChart P.raw x z = Operator.defect (P.loc x) z := by
  let y := a.chart x z
  have hm : a.chart x z ∈ (a.chart y).target := a.mem y
  have hd : DifferentiableAt ℝ (P.loc y) (a.transition x y z) :=
    (P.loc_smooth (a.change_mem hm)).differentiableAt (by simp)
  have hc : P.loc y ∘ a.transition x y =ᶠ[𝓝 z] P.F (P.index y) ∘ a.chart x := by
    filter_upwards [((a.chart x).continuousAt hz).preimage_mem_nhds
      ((a.chart y).open_target.mem_nhds hm)] with u hu
    exact congrArg (P.F (P.index y)) (a.change_chart hu)
  change (Operator.defect (P.loc y) (a.transition x y z)).compContinuousLinearMap
    (fderiv ℝ (a.transition x y) z) = _
  rw [← Operator.comp hd (P.compatible.holomorphic x y z hz hm),Operator.congr hc]
  exact P.agree hz (P.subset y hm) (P.subset x ((a.chart x).map_source hz))

def form : Form a ⊤ 1 := by
  refine ⟨P.raw,fun x h => (h trivial).elim,fun x z hz _ => ?_⟩
  apply (Operator.smooth (P.loc_smooth hz)).congr_of_eventuallyEq
  filter_upwards [(a.chart x).open_source.mem_nhds hz] with y hy using P.raw_chart hy

theorem local_pair : LocalPair P.form := by
  intro x
  refine ⟨Operator.gradient (Operator.realPart (P.loc x)),
    Operator.gradient (Operator.negImag (P.loc x)),?_⟩
  intro z hz
  have h := P.loc_smooth hz
  have h₁ := Operator.gradient_pair (Operator.real_smooth h)
  have h₂ := Operator.gradient_pair (Operator.imag_smooth h)
  exact ⟨h₁.1,h₂.1,h₁.2,h₂.2,P.raw_chart hz⟩
end Potentials

end Cover
end
end ConjectureE.BrauerGeometry.Surface
