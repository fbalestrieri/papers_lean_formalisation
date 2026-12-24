import ConjectureE.BrauerGeometry.PicardArc
import ConjectureE.GeometricCohomology.DeRham.Kahler

/-! # Compatible coordinates subordinate to an analytic cover -/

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

theorem subordinate [SmoothOfRelativeDimension 2 p]
    (ho : ∀ i, IsOpen (U i)) {b : Pt p → ι} (hb : ∀ x, x ∈ U (b x)) :
    ∃ a : SmoothAtlas p 2, CompatibleAtlas a ∧ ∀ x, (a.chart x).target ⊆ U (b x) := by
  choose e he hm using smooth_coord (n := 2) (p := p)
  let W (x : Pt p) := (e x).source ∩ e x ⁻¹' U (b x)
  have hw (x : Pt p) : IsOpen (W x) := (e x).isOpen_inter_preimage (ho (b x))
  let C (x : Pt p) := (e x).restrOpen (W x) (hw x)
  have hc (x : Pt p) : ChartOn (C x) :=
    fun z hz => (he x z hz.1).restr _ (hw x) hz.2
  have ht (x : Pt p) : x ∈ (C x).target := by
    have hz := (e x).map_target (hm x)
    refine ⟨hm x,hz,?_⟩
    change e x ((e x).symm x) ∈ U (b x)
    rw [(e x).right_inv (hm x)]
    exact hb x
  have hU (x : Pt p) : (C x).target ⊆ U (b x) := by
    intro y hy
    have hz : e x ((e x).symm y) ∈ U (b x) := hy.2.2
    rwa [(e x).right_inv hy.1] at hz
  exact ⟨⟨C,ht,fun x y z hz hy =>
    ((hc x).transition (hc y) z hz hy).contDiffAt.restrict_scalars ℝ⟩,hc,hU⟩

theorem kahler [SmoothOfRelativeDimension 2 p] (hp : Variety p) (ha : CompatibleAtlas a) :
    ∃ w, Structure a w := by
  obtain ⟨_,j,hj,H⟩ := hp.projective
  exact ⟨Polarization.induced j H ha, Polarization.induced_closed j H ha, ha.holomorphic,
    Polarization.induced_invariant j H ha, Polarization.induced_positive j H ha⟩

def SmoothOn (a : SmoothAtlas p 2) (f : Pt p → ℂ) (s : Set (Pt p)) : Prop :=
  ∀ x z, z ∈ (a.chart x).source → a.chart x z ∈ s →
    ContDiffAt ℝ ∞ (f ∘ a.chart x) z

variable (ha : CompatibleAtlas a)
include ha

theorem along (hf : Hol (arcs p) f s) (x : Pt p) :
    Hol (eucl (V)) (f ∘ a.chart x) ((a.chart x).source ∩ a.chart x ⁻¹' s) :=
  hf.comp (fun z hz => (arcs_chart (ha x)).forward z hz.1) fun _ hh => hh.2

theorem smooth (ho : IsOpen s) (hf : Hol (arcs p) f s) : SmoothOn a f s :=
  fun x _ hz hx =>
    Limits.arc_smooth ((a.chart x).isOpen_inter_preimage ho) (along ha hf x) ⟨hz,hx⟩

theorem diff (ho : IsOpen s) (hf : Hol (arcs p) f s)
    (x : Pt p) (z : V) (hz : z ∈ (a.chart x).source) (hx : a.chart x z ∈ s) :
    DifferentiableAt ℂ (f ∘ a.chart x) z :=
  Limits.arc_complex ((a.chart x).isOpen_inter_preimage ho) (along ha hf x) ⟨hz,hx⟩

theorem hol (ho : IsOpen s)
    (hf : ∀ x z, z ∈ (a.chart x).source → a.chart x z ∈ s →
      DifferentiableAt ℂ (f ∘ a.chart x) z) :
    Hol (arcs p) f s := by
  intro x hx
  let e := a.chart x
  have he := Limits.arc_of_complex (g := f ∘ e) (e.isOpen_inter_preimage ho)
    (fun z hz => hf _ z hz.1 hz.2)
  have hc : e.symm x ∈ e.source ∩ e ⁻¹' s :=
    ⟨a.centre_mem x,show e (e.symm x) ∈ s by rw [e.right_inv (a.mem x)]; exact hx⟩
  apply ((he _ hc).comp ((arcs_chart (ha x)).backward _ (a.mem x))).congr
  filter_upwards [e.open_target.mem_nhds (a.mem x)] with y hy using congrArg f (e.right_inv hy)

end Cover
end
end ConjectureE.BrauerGeometry.Surface
