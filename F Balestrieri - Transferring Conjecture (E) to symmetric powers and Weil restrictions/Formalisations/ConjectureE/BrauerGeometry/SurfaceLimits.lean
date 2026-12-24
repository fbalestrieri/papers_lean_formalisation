import ConjectureE.BrauerGeometry.SurfaceHolomorphic

/-! # Limits of pairs of approximately closed real one-forms -/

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

namespace Limits
open MeasureTheory Topology Filter Metric Set
open scoped ContDiff Convolution Topology Pointwise
open Regularity
variable {ι : Type} {l : Filter ι}
    {μ : Measure (V)} [μ.IsAddHaarMeasure] {U K : Set (V)}

variable {u v : ι → (V) → A 1} {f : (V) → A 1}
    {χ : (V) → ℝ} {r : ℝ}

structure Sequence (μ : Measure (V)) (l : Filter ι) (U : Set (V)) (u : ι → (V) → A 1) : Prop where
  smooth : LocalSmooth U u
  cauchy : LocalSquare μ l U u
  small : LocalSmall μ l U (fun i => extDeriv (u i))

structure PairDatum (μ : Measure (V)) (l : Filter ι) (U : Set (V))
    (u v : ι → (V) → A 1) : Prop where
  openU : IsOpen U
  left : Sequence μ l U u
  right : Sequence μ l U v
  matchForm : LocalSmall μ l U (fun i z => v i z - twist 1 (u i z))

theorem Sequence.convolve [l.NeBot] (h : Sequence μ l U u)
    (ho : IsOpen U) (hχ : Test χ) (hs : tsupport χ ⊆ U) (hr : 0 < r) :
    ∃ f : (V) → A 1,
      TendstoUniformly (fun i => average μ (mollifier μ r) (χ • u i)) f l ∧
      Differentiable ℝ f ∧
      ∀ x : V, closedBall x r ⊆ U → (∀ z ∈ ball x r, χ z = 1) → extDeriv f x = 0 := by
  have hw := mollifier_unit μ r hr
  have ht := h.smooth.test hχ hs
  obtain ⟨f,hf,hg,hf'⟩ := smooth_limit ht (h.cauchy.cut h.smooth hχ hs) hw.test
  refine ⟨f,hf,hf',fun x hx he => ?_⟩
  have hd : LocalSmooth U (fun i => extDeriv (u i)) :=
    fun i z hz => smooth_ext (h.smooth i z hz)
  apply limit_equation (D := Alt.raise (V) 1) ht hw hg ho h.small hd hx
  intro i z hz
  have he' : (χ • u i) =ᶠ[𝓝 z] u i := by
    filter_upwards [isOpen_ball.eventually_mem hz] with t ht
    change χ t • u i t = _
    rw [he t ht,one_smul]
  exact he'.extDeriv_eq

theorem PairDatum.zero (h : PairDatum μ l U u v) (hχ : Test χ) (hs : tsupport χ ⊆ U)
    (hr : 0 < r) (x : V) :
    Tendsto (fun i => average μ (mollifier μ r) (χ • v i) x -
      twist 1 (average μ (mollifier μ r) (χ • u i) x)) l (𝓝 0) := by
  let R (i : ι) (z : V) := v i z - twist 1 (u i z)
  have hc : LocalSmooth U R :=
    fun i z hz => (h.right.smooth i z hz).sub
      ((twist 1).contDiff.comp_contDiffAt z (h.left.smooth i z hz))
  have he := h.matchForm.cut hc hχ hs
  have hw := (mollifier_unit μ r hr).test
  have ht : Tendsto (fun i => average μ (mollifier μ r) (χ • R i) x) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hd,hδ⟩ := uniform_bound μ (F := A 1) (average μ (mollifier μ r))
      (fun f _ c => average_smul μ _ f c) (square_nonneg μ _) (fun _ hf => hw.pointwise hf) hε
    filter_upwards [he.eventually (gt_mem_nhds hd)] with i hi
    rw [dist_zero_right]
    exact hδ _ (hc.test hχ hs i) hi _
  apply ht.congr
  intro i
  have hu := h.left.smooth.test hχ hs i
  have hv := h.right.smooth.test hχ hs i
  have ha : χ • R i = χ • v i - twist 1 ∘ (χ • u i) := by
    funext z
    change χ z • (v i z - twist 1 (u i z)) = χ z • (v i z) - twist 1 (χ z • u i z)
    rw [smul_sub,map_smul]
  have ht' : Test (twist 1 ∘ (χ • u i)) :=
    ⟨(twist 1).contDiff.comp hu.smooth,hu.compact.comp_left (map_zero _)⟩
  rw [ha,hw.average_sub hv ht',Pi.sub_apply,hw.linear hu]
  rfl

theorem PairDatum.regularize [l.NeBot] (h : PairDatum μ l U u v)
    (hχ : Test χ) (hs : tsupport χ ⊆ U) (hr : 0 < r) :
    ∃ f : (V) → A 1,
      TendstoUniformly (fun i => average μ (mollifier μ r) (χ • u i)) f l ∧
      Differentiable ℝ f ∧
      ∀ x : V, closedBall x r ⊆ U → (∀ z ∈ ball x r, χ z = 1) → Both f x := by
  obtain ⟨f,hf,hd,h₁⟩ := h.left.convolve h.openU hχ hs hr
  obtain ⟨g,hg,_,h₂⟩ := h.right.convolve h.openU hχ hs hr
  have he : g = twist 1 ∘ f := by
    funext x
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique ((hg.tendsto_at x).sub
      ((twist 1).continuous.continuousAt.tendsto.comp (hf.tendsto_at x))) (h.zero hχ hs hr x)
  rw [he] at h₂
  exact ⟨f,hf,hd,fun x hx hχ' => ⟨h₁ x hx hχ',h₂ x hx hχ'⟩⟩

end Limits

end
end ConjectureE.BrauerGeometry.Surface
