import ConjectureE.BrauerGeometry.SurfaceLimits
import ConjectureE.GeometricCohomology.HarmonicStabilization
import ConjectureE.GeometricCohomology.HarmonicSwap
import ConjectureE.GeometricCohomology.HarmonicUniqueness

/-! # Smooth local representatives in square norm -/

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

def CommonLimit (μ : Measure (V)) (l : Filter ι)
    (u : ι → (V) → A 1) (r : ℝ) (W : Set (V)) (f : (V) → A 1) : Prop :=
  TendstoUniformly (fun i => average μ (mollifier μ r) (u i)) f l ∧
  Differentiable ℝ f ∧ ∀ z ∈ W, Both f z

variable [l.NeBot]

theorem PairDatum.interior (h : PairDatum μ l U u v)
    {δ : ℝ} (hK : cthickening δ K ⊆ U) (hχ : Test χ) (hs : tsupport χ ⊆ U)
    (he : ∀ z ∈ cthickening δ K, χ z = 1) (hr : 0 < r) (hr' : r ≤ δ/2) :
    ∃ f, CommonLimit μ l (fun i => χ • u i) r (thickening (δ/2) K) f := by
  obtain ⟨f,h₁,h₂,h₄⟩ := h.regularize hχ hs hr
  refine ⟨f,h₁,h₂,fun z hz => ?_⟩
  have hsub : closedBall z r ⊆ cthickening δ K := by
    obtain ⟨x,hx,hxz⟩ := mem_thickening_iff.mp hz
    intro y hy
    refine (closure_thickening_subset_cthickening _ _) (subset_closure ?_)
    apply mem_thickening_iff.mpr
    refine ⟨x,hx,(dist_triangle y z x).trans_lt ?_⟩
    exact (add_lt_add_of_le_of_lt ((mem_closedBall.mp hy).trans hr') hxz).trans_eq (add_halves δ)
  exact h₄ _ (hsub.trans hK) (fun y hy => he y (hsub (ball_subset_closedBall hy)))

theorem CommonLimit.agree {s δ : ℝ} {g : (V) → A 1}
    (hu : ∀ i, Test (u i)) (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ δ) (hs' : s ≤ δ)
    (hf : CommonLimit μ l u r (thickening δ K) f)
    (hg : CommonLimit μ l u s (thickening δ K) g) : EqOn f g K := by
  obtain ⟨h₁,h₂,h₄⟩ := hf
  obtain ⟨g₁,g₂,g₄⟩ := hg
  intro x hx
  have hb : ball x δ ⊆ thickening δ K := fun z hz => mem_thickening_iff.mpr ⟨x,hx,hz⟩
  have h := limit_swap (mollifier_unit μ r hr) (mollifier_unit μ s hs) hu
    h₂.continuous g₂.continuous h₁ g₁ x
  rw [paired_mean μ hr g₂ (fun z hz => g₄ z (hb (ball_subset_ball hr' hz))),
    paired_mean μ hs h₂ (fun z hz => h₄ z (hb (ball_subset_ball hs' hz)))] at h
  exact h.symm

theorem PairDatum.on_compact (h : PairDatum μ l U u v)
    (hc : IsCompact K) (hk : K ⊆ U) :
    ∃ f : (V) → A 1, Differentiable ℝ f ∧
      (∀ z ∈ K, ContDiffAt ℝ ∞ f z) ∧ (∀ z ∈ K, Both f z) ∧
      ∀ L : Set (V), IsCompact L → L ⊆ K →
        Tendsto (fun i => ∫ z in L, ‖u i z - f z‖ ^ 2 ∂μ) l (𝓝 0) := by
  obtain ⟨δ,hδ,hd⟩ := hc.exists_cthickening_subset_open h.openU hk
  obtain ⟨χ,hχ,hs,he⟩ := compact_cutoff hc.cthickening h.openU hd
  have hpos := half_pos hδ
  obtain ⟨f,hf⟩ := h.interior hd hχ hs he hpos le_rfl
  have hK := thick K hpos
  refine ⟨f,hf.2.1,fun x hx => paired_smooth μ isOpen_thickening hf.2.1 hf.2.2 (hK hx),
    fun x hx => hf.2.2 x (hK hx),fun L hL hLK => ?_⟩
  have ht := h.left.smooth.test hχ hs
  have h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ g, TendstoUniformly
      (fun i => average μ (mollifier μ r) (χ • u i)) g l ∧ EqOn f g L := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpos)]
      with r hr hrr
    obtain ⟨g,hg⟩ := h.interior hd hχ hs he hr (le_of_lt hrr)
    exact ⟨g,hg.1,(CommonLimit.agree ht hpos hr le_rfl (le_of_lt hrr) hf hg).mono hLK⟩
  apply (stabilized hL ht (h.left.cauchy.cut h.left.smooth hχ hs) (mollifier_unit μ) h₁).congr
  intro i
  apply setIntegral_congr_fun hL.measurableSet
  intro z hz
  have h₀ : z ∈ cthickening δ K := (closure_thickening_subset_cthickening _ _)
    (subset_closure (thick K hδ (hLK hz)))
  change ‖χ z • u i z - f z‖ ^ 2 = _
  rw [he z h₀,one_smul]

theorem PairDatum.local_solution (h : PairDatum μ l U u v)
    (hc : IsCompact K) (hk : K ⊆ U) :
    ∃ (L : Set (V)) (f : (V) → A 1), K ⊆ _root_.interior L ∧ L ⊆ U ∧
      Represents μ l u L f ∧ (∀ z ∈ L, ContDiffAt ℝ ∞ f z) ∧ (∀ z ∈ L, Both f z) := by
  obtain ⟨δ,hδ,hd⟩ := hc.exists_cthickening_subset_open h.openU hk
  obtain ⟨g,hg,hs,hc',he⟩ := h.on_compact hc.cthickening hd
  refine ⟨_,g,?_,hd,⟨hg.continuous,he⟩,hs,hc'⟩
  exact (thick K hδ).trans (interior_maximal (subset_closure.trans
    (closure_thickening_subset_cthickening _ _)) isOpen_thickening)

theorem PairDatum.solution (h : PairDatum μ l U u v) :
    ∃ f : (V) → A 1, (∀ z ∈ U, ContDiffAt ℝ ∞ f z) ∧ (∀ z ∈ U, Both f z) ∧
      ∀ K : Set (V), IsCompact K → K ⊆ U →
        Tendsto (fun i => ∫ z in K, ‖u i z - f z‖ ^ 2 ∂μ) l (𝓝 0) := by
  classical
  have hh (x : U) := h.local_solution (isCompact_singleton (x := x.val))
    (singleton_subset_iff.mpr x.property)
  choose L g hm hs hr hd he using hh
  let f (z : V) := if hz : z ∈ U then g ⟨z,hz⟩ z else 0
  have hag {S : Set (V)} {v : (V) → A 1} (hj : S ⊆ U)
      (hv : Represents μ l u S v) : EqOn f v (_root_.interior S) := by
    intro x hx
    have hu := hj (interior_subset hx)
    rw [show f x = g ⟨x,hu⟩ x from dif_pos hu]
    exact Represents.unique h.left.smooth (hr ⟨x,hu⟩) hv (hs _)
      (mem_interior_iff_mem_nhds.mp (hm _ (mem_singleton x)))
      (mem_interior_iff_mem_nhds.mp hx)
  have heq (x : U) : f =ᶠ[𝓝 x.val] g x :=
    (isOpen_interior.eventually_mem (hm x (mem_singleton _))).mono
      fun _ hy => hag (hs x) (hr x) hy
  refine ⟨f,fun x hx => ?_,fun x hx => ?_,fun K hc hk => ?_⟩
  · let t : U := ⟨x,hx⟩
    exact (hd t _ (interior_subset (hm t (mem_singleton _)))).congr_of_eventuallyEq (heq t)
  · let t : U := ⟨x,hx⟩
    have hg := he t _ (interior_subset (hm t (mem_singleton _)))
    have hh : twist 1 ∘ f =ᶠ[𝓝 x] twist 1 ∘ g t :=
      (heq t).mono (fun _ hx => congrArg (twist 1) hx)
    exact ⟨(heq t).extDeriv_eq.trans hg.1,hh.extDeriv_eq.trans hg.2⟩
  · obtain ⟨S,v,hK,hj,hv,_⟩ := h.local_solution hc hk
    apply (hv.2 K hc (hK.trans interior_subset)).congr
    intro i
    exact setIntegral_congr_fun hc.measurableSet fun z hz => by
      rw [hag hj hv (hK hz)]

end Limits

end
end ConjectureE.BrauerGeometry.Surface
