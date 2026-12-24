import ConjectureE.GeometricCohomology.Jets.PartitionControl

/-! # Passing from a local coercive identity to square convergence -/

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
    {β : Basis (Fin k) ℝ E} {u : ι → Form a ⊤ n} {v : ι → Form a ⊤ p}
    {w : ι → Form a ⊤ q} {g : ι → Form a ⊤ k}

theorem finite_estimate {κ : Type} (s : Finset κ)
    (Q R T : κ → ι → ℝ) (hp : ∀ i ∈ s, ∀ j, 0 ≤ Q i j)
    (h : ∀ i ∈ s, ∀ j, Q i j ≤ R i j + T i j)
    (hr : ∀ j, ∑ i ∈ s, R i j = 0)
    (ht : ∀ i ∈ s, Tendsto (T i) l (𝓝 0)) :
    ∀ i ∈ s, Tendsto (Q i) l (𝓝 0) := by
  intro i hi
  have he := tendsto_finsetSum s ht
  simp only [Finset.sum_const_zero] at he
  refine squeeze_zero (hp i hi) ?_ he
  intro j
  refine le_trans (Finset.single_le_sum (f := fun k => Q k j)
    (fun k hk => hp k hk j) hi) ?_
  have h₁ := Finset.sum_le_sum (s := s) (f := fun k => Q k j)
    (g := fun k => R k j + T k j) (fun k hk => h k hk j)
  rw [Finset.sum_add_distrib,hr j,zero_add] at h₁
  exact h₁

theorem integrated_estimate (ha : a.Oriented) (hv : Small β.addHaar l v)
    (hw : Small β.addHaar l w) (hg : ∀ i, DeRham.integral ha β (g i) = 0)
    (h : ∀ (x : X) (K : Set E), IsCompact K → K ⊆ (a.chart x).source →
      ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ i, ∀ z ∈ K,
      ‖a.inChart (u i).val x z‖^2 ≤ B * (a.inChart (g i).val x z β +
        C * (‖a.inChart (v i).val x z‖^2 + ‖a.inChart (w i).val x z‖^2))) :
    Small β.addHaar l u := by
  obtain ⟨b,hb⟩ := chart_partition a
  let K := pieceSet b
  have hc : ∀ x, IsCompact (K x) := fun x => piece_compact (hb x)
  have hs : ∀ x, K x ⊆ (a.chart x).source := fun x => piece_subset (hb x)
  choose B C hB hC he using fun x => h x (K x) (hc x) (hs x)
  let Q := fun x i => square β.addHaar (present x (part b x (u i))) / B x
  let R := fun x i => integralAt β.addHaar β x (part b x (g i))
  let T := fun x i => C x * (localSquare β.addHaar x (K x) (v i) +
    localSquare β.addHaar x (K x) (w i))
  have hr (i : ι) : ∑ x ∈ b.indices, R x i = 0 :=
    (DeRham.integral_sum ha β b hb (g i)).symm.trans (hg i)
  have ht (x : X) : Tendsto (T x) l (𝓝 0) := by
    have hh := ((hv x _ (hc x) (hs x)).add (hw x _ (hc x) (hs x))).const_mul (C x)
    rw [add_zero,mul_zero] at hh
    exact hh
  have hQ := finite_estimate b.indices Q R T
    (fun x _ _ => div_nonneg (square_nonneg _ _) (hB x).le)
    (fun x hx i => piece_bound hx (hB x) (hC x) (hb x) (he x i)) hr (fun x _ => ht x)
  have hu (x : X) (hx : x ∈ b.indices) :
      Small β.addHaar l (fun i => part b x (u i)) := by
    refine small_of_supported ha (isClosed_tsupport _).isCompact (hb x)
      (Eventually.of_forall fun _ => support_part _ _ _) ?_
    have hf := (hQ x hx).mul_const (B x)
    rw [zero_mul] at hf
    exact hf.congr fun i => div_mul_cancel₀ _ (hB x).ne'
  have hl := Small.sum b.indices (fun x i => part b x (u i)) hu
  have hz (i : ι) : ∑ x ∈ b.indices, part b x (u i) = u i := part_sum b _
  simp_rw [hz] at hl
  exact hl

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
