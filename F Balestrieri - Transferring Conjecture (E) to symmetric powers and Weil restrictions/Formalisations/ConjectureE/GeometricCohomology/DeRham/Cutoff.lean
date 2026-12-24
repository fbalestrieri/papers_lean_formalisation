import ConjectureE.GeometricCohomology.DeRham.Poincare
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth cutoff functions and finite partitions of unity -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X Y Z : TopCat.{0}} {n m : ℕ}

variable {a : Atlas E X} {U V W : Opens X} {x y : X} {z : E}

open Metric
variable [FiniteDimensional ℝ E]

def SmoothScalar (a : Atlas E X) (f : X → ℝ) : Prop :=
  ∀ x z, z ∈ (a.chart x).source → ContDiffAt ℝ ∞ (f ∘ a.chart x) z

omit [FiniteDimensional ℝ E] in
theorem SmoothScalar.continuous {f : X → ℝ} (hf : SmoothScalar a f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have H := (hf x _ (a.centre_mem x)).continuousAt.comp
    (f := (a.chart x).symm) ((a.chart x).symm.continuousAt (a.mem x))
  exact H.congr <| ((a.chart x).open_target.eventually_mem (a.mem x)).mono
    fun _ hy => congrArg f ((a.chart x).right_inv hy)

omit [FiniteDimensional ℝ E] in
theorem SmoothScalar.act {f : X → ℝ} (hf : SmoothScalar a f) (u : Form a U n) :
    (fun x => f x • u.val x) ∈ Form a U n := by
  refine ⟨fun x hx => by simp only [Form.outside u x hx,smul_zero],fun x z hz hu => ?_⟩
  exact (hf _ _ hz).smul (Form.smooth u x hz hu)

theorem cutoff [T2Space X] (a : Atlas E X) (h : x ∈ U) :
    ∃ f : X → ℝ, SmoothScalar a f ∧ (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ tsupport f ⊆ U := by
  obtain ⟨g,hg,hc,hs,hn,hv⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Form.near (a.centre_mem x) ((a.chart_centre x).symm ▸ h))
  have hs' : tsupport g ⊆ (a.chart x).source := fun _ hz => (hg hz).1
  let f := (a.chart x).target.indicator (g ∘ (a.chart x).symm)
  have he : tsupport f ⊆ a.chart x '' tsupport g := by
    refine closure_minimal ?_ (hc.image_of_continuousOn ((a.chart x).continuousOn.mono hs')).isClosed
    intro y hy
    by_cases hm : y ∈ (a.chart x).target
    · refine ⟨(a.chart x).symm y,subset_closure ?_,(a.chart x).right_inv hm⟩
      change f y ≠ 0 at hy
      rw [show f y = _ from Set.indicator_of_mem hm _] at hy
      exact hy
    exact False.elim (hy (Set.indicator_of_notMem hm _))
  refine ⟨f,?_,fun y => ?_,?_,he.trans (Set.image_subset_iff.mpr (fun z hz => (hg hz).2))⟩
  · intro y z hz
    by_cases hm : a.chart y z ∈ (a.chart x).target
    · apply (hs.contDiffAt.comp z (a.smooth y x z hz hm)).congr_of_eventuallyEq
      filter_upwards [((a.chart y).continuousAt hz).preimage_mem_nhds
        ((a.chart x).open_target.mem_nhds hm)] with t hv
      exact Set.indicator_of_mem (show a.chart y t ∈ (a.chart x).target from hv) (g ∘ (a.chart x).symm)
    have ht : a.chart y z ∉ tsupport f := by
      intro hu
      obtain ⟨v,hv,he'⟩ := he hu
      exact hm (he' ▸ (a.chart x).map_source (hs' hv))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (((a.chart y).continuousAt hz).tendsto.eventually
        (notMem_tsupport_iff_eventuallyEq.mp ht))
  · by_cases hm : y ∈ (a.chart x).target
    · rw [show f y = _ from Set.indicator_of_mem hm _]
      exact (hn ⟨_,rfl⟩).1
    rw [show f y = 0 from Set.indicator_of_notMem hm _]
  rw [show f x = _ from Set.indicator_of_mem (a.mem x) _]
  exact hv

structure Partition (a : Atlas E X) where
  indices : Finset X
  f : X → X → ℝ
  smooth : ∀ i, SmoothScalar a (f i)
  nonneg : ∀ i x, 0 ≤ f i x
  total : ∀ x, ∑ i ∈ indices, f i x = 1

variable [CompactSpace X] [T2Space X]

theorem partition (a : Atlas E X) (U : X → Opens X) (hu : ∀ x, x ∈ U x) :
    ∃ b : Partition a, ∀ i, tsupport (b.f i) ⊆ U i := by
  choose f hs hn hx ht using fun x => cutoff a (hu x)
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => {y : X | 0 < f x y})
    (fun x => isOpen_lt continuous_const (hs x).continuous)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,show 0 < f x x by rw [hx];exact zero_lt_one⟩)
  let d := fun x => ∑ i ∈ I, f i x
  have hd (x) : 0 < d x := by
    obtain ⟨i,hi,hy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
    exact Finset.sum_pos' (fun j _ => hn j x) ⟨i,hi,hy⟩
  have he : SmoothScalar a d := by
    intro x z hz
    exact ContDiffAt.sum fun i _ => hs i x z hz
  let g := fun i x => f i x / d x
  have hgs (i) : SmoothScalar a (g i) := fun x z hz =>
    (hs i x z hz).div (he x z hz) (hd _).ne'
  have hg (x) : ∑ i ∈ I, g i x = 1 := by
    unfold g
    rw [← Finset.sum_div]
    exact div_self (hd x).ne'
  refine ⟨⟨I,g,hgs,fun i x => div_nonneg (hn i x) (hd x).le,hg⟩,fun i => ?_⟩
  apply Set.Subset.trans _ (ht i)
  apply closure_mono
  intro x h
  exact fun h0 => h (show f i x / d x = 0 by rw [h0,zero_div])

def patches (a : Atlas E X) (x : X) : Opens X :=
  ⟨(a.chart x).target,(a.chart x).open_target⟩

theorem chart_partition (a : Atlas E X) :
    ∃ b : Partition a, ∀ i, tsupport (b.f i) ⊆ (a.chart i).target :=
  partition a (patches a) a.mem

omit [CompactSpace X] [T2Space X] [FiniteDimensional ℝ E] in
theorem part_sum (b : Partition a) (u : Form a U n) :
    (∑ i ∈ b.indices, (⟨_,(b.smooth i).act u⟩ : Form a U n)) = u := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  funext x
  rw [Finset.sum_apply]
  change ∑ i ∈ b.indices, b.f i x • u.val x = u.val x
  rw [← Finset.sum_smul,b.total,one_smul]

end DeRham

end
end ConjectureE.GeometricCohomology
