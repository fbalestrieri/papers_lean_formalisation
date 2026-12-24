import ConjectureE.GeometricCohomology.Jets.LocalIntegral

/-! # Localization of first-order differential estimates by a partition of unity -/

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

variable {p q : ℕ} [T2Space X] [CompactSpace X]
    {β : Basis (Fin k) ℝ E} {K : Set E} {B C : ℝ}

omit [FiniteDimensional ℝ E] [T2Space X] [CompactSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem part_at (u : Form a ⊤ n) (b : DeRham.Partition a) (x : X) (z : E) :
    a.inChart (part b x u).val x z = b.f x (a.chart x z) • a.inChart u.val x z := rfl

omit [FiniteDimensional ℝ E] [T2Space X] [CompactSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem part_bound (hi : x ∈ b.indices) (hB : 0 < B) (hC : 0 < C) (z : E)
    {u : Form a ⊤ n} {v : Form a ⊤ p} {w : Form a ⊤ q} {g : Form a ⊤ k}
    (h : ‖a.inChart u.val x z‖^2 ≤
      B * (a.inChart g.val x z β + C * (‖a.inChart v.val x z‖^2 + ‖a.inChart w.val x z‖^2))) :
    ‖a.inChart (part b x u).val x z‖^2 ≤ B *
      (a.inChart (part b x g).val x z β + C * (‖a.inChart v.val x z‖^2 + ‖a.inChart w.val x z‖^2)) := by
  let r := b.f x (a.chart x z)
  have hn : 0 ≤ r := b.nonneg _ _
  have hr : r ≤ 1 := (Finset.single_le_sum (f := fun i => b.f i (a.chart x z))
    (fun i _ => b.nonneg i _) hi).trans_eq (b.total _)
  rw [part_at,part_at,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn,mul_pow,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left h hn
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_of_le_one hn hr (show 2 ≠ 0 by decide))
    (sq_nonneg ‖a.inChart u.val x z‖)
  refine h₂.trans (h₁.trans ?_)
  rw [mul_left_comm r B,mul_add]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_of_le_one_left (by positivity) hr) _) hB.le

omit [FiniteDimensional ℝ E] [T2Space X] [CompactSpace X] in
theorem part_local (hi : x ∈ b.indices) (hB : 0 < B) (hC : 0 < C)
    (hc : IsCompact K) (hx : K ⊆ (a.chart x).source)
    {u : Form a ⊤ n} {v : Form a ⊤ p} {w : Form a ⊤ q} {g : Form a ⊤ k}
    (h : ∀ z ∈ K, ‖a.inChart u.val x z‖^2 ≤
      B * (a.inChart g.val x z β + C * (‖a.inChart v.val x z‖^2 + ‖a.inChart w.val x z‖^2))) :
    localSquare β.addHaar x K (part b x u) / B ≤
      (∫ z in K, a.inChart (part b x g).val x z β ∂β.addHaar) +
      C * (localSquare β.addHaar x K v + localSquare β.addHaar x K w) := by
  have hv := chart_integrable (μ := β.addHaar) v hc hx
  have hw := chart_integrable (μ := β.addHaar) w hc hx
  have hg : IntegrableOn (fun z => a.inChart (part b x g).val x z β) K β.addHaar :=
    ((ContinuousAlternatingMap.apply ℝ E ℝ β).continuous.comp_continuousOn
      (chart_continuous (part b x g) hx)).integrableOn_compact hc
  rw [div_le_iff₀' hB]
  unfold localSquare
  erw [← integral_add hv hw,← integral_const_mul,
    ← integral_add hg ((hv.add hw).const_mul C),← integral_const_mul]
  exact setIntegral_mono_on (chart_integrable _ hc hx)
    ((hg.add ((hv.add hw).const_mul C)).const_mul B) hc.measurableSet
    fun z hz => part_bound hi hB hC z (h z hz)

def pieceSet (b : DeRham.Partition a) (x : X) :=
  (a.chart x).symm '' tsupport (b.f x)

omit [FiniteDimensional ℝ E] [T2Space X] [MeasurableSpace E] [BorelSpace E] in
theorem piece_compact (hx : tsupport (b.f x) ⊆ (a.chart x).target) :
    IsCompact (pieceSet b x) :=
  (isClosed_tsupport _).isCompact.image_of_continuousOn ((a.chart x).symm.continuousOn.mono hx)

omit [FiniteDimensional ℝ E] [T2Space X] [CompactSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem piece_subset (hx : tsupport (b.f x) ⊆ (a.chart x).target) :
    pieceSet b x ⊆ (a.chart x).source :=
  image_subset_iff.mpr (fun _ hz => (a.chart x).map_target (hx hz))

omit [FiniteDimensional ℝ E] [T2Space X] [MeasurableSpace E] [BorelSpace E] in
theorem piece_support (hx : tsupport (b.f x) ⊆ (a.chart x).target) (u : Form a ⊤ n) :
    tsupport (present x (part b x u)) ⊆ pieceSet b x :=
  support_present (isClosed_tsupport _).isCompact hx (support_part _ _ _)

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem piece_bound (hi : x ∈ b.indices) (hB : 0 < B) (hC : 0 < C)
    (hx : tsupport (b.f x) ⊆ (a.chart x).target)
    {u : Form a ⊤ n} {v : Form a ⊤ p} {w : Form a ⊤ q} {g : Form a ⊤ k}
    (h : ∀ z ∈ pieceSet b x, ‖a.inChart u.val x z‖^2 ≤
      B * (a.inChart g.val x z β + C * (‖a.inChart v.val x z‖^2 + ‖a.inChart w.val x z‖^2))) :
    square β.addHaar (present x (part b x u)) / B ≤
      integralAt β.addHaar β x (part b x g) +
      C * (localSquare β.addHaar x (pieceSet b x) v + localSquare β.addHaar x (pieceSet b x) w) := by
  have hc := piece_compact hx
  have hs := piece_subset hx
  have he : (∫ z in pieceSet b x, a.inChart (part b x g).val x z β ∂β.addHaar) =
      integralAt β.addHaar β x (part b x g) := by
    unfold integralAt
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := pieceSet b x)
      (μ := β.addHaar) (f := coefficient β x (part b x g))]
    · apply setIntegral_congr_fun hc.measurableSet
      intro z hz
      rw [coefficient,present_mem _ (hs hz)]
    intro z hz
    rw [coefficient,image_eq_zero_of_notMem_tsupport (fun h => hz (piece_support hx g h))]
    rfl
  rw [← local_eq_present _ hc hs (piece_support hx u),← he]
  exact part_local hi hB hC hc hs h

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
