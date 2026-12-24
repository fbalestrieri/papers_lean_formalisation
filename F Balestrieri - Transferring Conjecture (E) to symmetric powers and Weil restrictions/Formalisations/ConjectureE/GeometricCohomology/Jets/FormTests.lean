import ConjectureE.GeometricCohomology.Jets.AlternatingTests
import ConjectureE.GeometricCohomology.DeRham.Wedge

/-! # Testing weak derivatives of forms by global wedge products -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

namespace Smoothing

open MeasureTheory Topology Filter Metric Set
open scoped ContDiff Convolution Topology
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

open DeRham TopologicalSpace Module
open scoped Pointwise
variable {X : TopCat.{0}} {a : Atlas E X} {x : X} {n m k : ℕ}

attribute [local instance] formGroup altGroup altSpace
open Multiplier
variable {ι : Type} {l : Filter ι} {b : DeRham.Partition a}

variable [T2Space X] [CompactSpace X] {φ : E → ℝ} {β : Basis (Fin k) ℝ E}

omit [CompactSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem realize_test (v : Alt E m) (hφ : Test φ) {S : Set X}
    (hs : IsCompact S) (hx : S ⊆ (a.chart x).target) :
    ∃ t : Form a ⊤ m, tsupport t.val ⊆ (a.chart x).target ∧
      ∀ z ∈ (a.chart x).source, a.chart x z ∈ S → a.inChart t.val x z = φ z • v := by
  have hc := hs.image_of_continuousOn ((a.chart x).symm.continuousOn.mono hx)
  have he : (a.chart x).symm '' S ⊆ (a.chart x).source :=
    image_subset_iff.mpr (fun _ hz => (a.chart x).map_target (hx hz))
  obtain ⟨χ,hχ,hχ',h⟩ := compact_cutoff hc (a.chart x).open_source he
  let f := fun z => χ z • φ z • v
  have hf : Test f := ⟨hχ.smooth.smul (hφ.smooth.smul contDiff_const),
    hχ.compact.smul_right (f' := fun z => φ z • v)⟩
  have ht : tsupport f ⊆ (a.chart x).source := by
    refine Subset.trans (closure_mono ?_) hχ'
    intro z hz h'
    exact hz (by simp [f,h'])
  refine ⟨transfer hf ht,(support_transfer hf ht).trans (chart_image_subset ht),fun z hz hs' => ?_⟩
  have hp : z ∈ (a.chart x).symm '' S := ⟨_,hs',(a.chart x).left_inv hz⟩
  rw [← present_mem _ hz,present_transfer]
  simp only [f,h z hp,one_smul]

omit [CompactSpace X] [T2Space X] [MeasurableSpace E] [BorelSpace E] in
theorem support_wedge {u : Form a ⊤ m} {v : Form a ⊤ n} (hk : m + n = k) :
    tsupport (wedgeAt k u v hk).val ⊆ tsupport v.val := by
  apply closure_mono
  intro z hz h
  exact hz (by rw [wedgeAt_apply,h,Alt.wedge_zero_right])

omit [CompactSpace X] [T2Space X] [MeasurableSpace E] [BorelSpace E] in
theorem present_wedge (u : Form a ⊤ m) (v : Form a ⊤ n) (hk : m + n = k) (x : X) (z : E) :
    present x (wedgeAt k u v hk) z = Alt.wedgeAt k (present x u z) (present x v z) hk := by
  by_cases hz : z ∈ (a.chart x).source
  · rw [present_mem _ hz,present_mem u hz,present_mem v hz,wedge_chart _ _ _ hk]
  rw [present_zero _ hz,present_zero u hz,Alt.wedge_zero_left]

theorem test_integral (ha : a.Oriented) (β : Basis (Fin k) ℝ E) (hk : m + n = k)
    (hx : tsupport (b.f x) ⊆ (a.chart x).target) (v : Alt E m) (hφ : Test φ) :
    ∃ t : Form a ⊤ m, ∀ w : Form a ⊤ n,
      DeRham.integral ha β (wedgeAt k t w hk) =
        Alt.wedgeAt k v (∫ z, φ z • present x (part b x w) z ∂β.addHaar) hk β := by
  obtain ⟨t,_,ht⟩ := realize_test v hφ (isClosed_tsupport _).isCompact hx
  refine ⟨part b x t,fun w => ?_⟩
  have he : wedgeAt k (part b x t) w hk = wedgeAt k t (part b x w) hk := by
    apply Subtype.ext
    funext y
    rw [wedgeAt_apply,wedgeAt_apply,part_value,part_value,
      Alt.wedge_smul_left,Alt.wedge_smul_right]
  have hw := (support_part b x w).trans hx
  have hi : Integrable (fun z => φ z • present x (part b x w) z) β.addHaar :=
    (hφ.cont.smul (test_present hw).cont).integrable_of_hasCompactSupport
      (hφ.compact.smul_right (f' := present x (part b x w)))
  rw [he,DeRham.integral_eq ha β ((support_wedge hk).trans hw),
    ← wedgeEvaluation_apply,← (wedgeEvaluation β hk v).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with z
  rw [present_wedge,wedgeEvaluation_apply,Alt.wedge_smul_right]
  by_cases hz : z ∈ (a.chart x).source
  · by_cases hm : a.chart x z ∈ tsupport (b.f x)
    · rw [present_mem t hz,ht z hz hm,Alt.wedge_smul_left]
    rw [present_vanish (part b x w) (fun h => hm (support_part b x w h)),
      Alt.wedge_zero_right,Alt.wedge_zero_right,smul_zero]
  rw [present_zero (part b x w) hz,Alt.wedge_zero_right,Alt.wedge_zero_right,smul_zero]

theorem weak_from_wedge (ha : a.Oriented) (β : Basis (Fin k) ℝ E) (hk : m + (n+1) = k)
    {u : ι → Form a ⊤ n}
    (h : ∀ t : Form a ⊤ m, Tendsto (fun i =>
      DeRham.integral ha β (wedgeAt k t (d a ⊤ n (u i)) hk)) l (𝓝 0)) :
    WeaklyClosed β.addHaar l u := by
  intro b x hx φ hφ
  apply tendsto_of_wedge β hk
  intro v
  obtain ⟨t,ht⟩ := test_integral ha β hk hx v hφ
  exact (h t).congr fun i => ht _

theorem weak_from_exact (ha : a.Oriented) (β : Basis (Fin (k+1)) ℝ E) (hk : m + n = k)
    {u : ι → Form a ⊤ n}
    (h : ∀ t : Form a ⊤ m, Tendsto (fun i =>
      DeRham.integral ha β (wedgeAt (k+1) (d a ⊤ m t) (u i))) l (𝓝 0)) :
    WeaklyClosed β.addHaar l u := by
  apply weak_from_wedge ha β (m := m) (by omega)
  intro t
  have he := (h t).neg.const_mul (((-1:ℝ)^m)⁻¹)
  rw [neg_zero,mul_zero] at he
  refine he.congr fun i => ?_
  have hi := stokes ha β (wedgeAt k t (u i) hk)
  rw [d_wedge _ _ hk,map_add,map_smul,smul_eq_mul] at hi
  rw [← eq_neg_of_add_eq_zero_right hi,inv_mul_cancel_left₀ (by simp)]

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
