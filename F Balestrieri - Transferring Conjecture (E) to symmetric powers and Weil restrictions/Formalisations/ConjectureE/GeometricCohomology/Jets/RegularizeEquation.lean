import ConjectureE.GeometricCohomology.Jets.Regularize

/-! # Weak differential equations for regularized forms on a chart -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 250000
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

variable [T2Space X] [CompactSpace X] [l.NeBot] [l.IsCountablyGenerated]
    {u : ι → Form a ⊤ n} {v : ι → Form a ⊤ (m+1)}

omit [T2Space X] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem present_divergence {w : Form a ⊤ m} (hw : tsupport w.val ⊆ (a.chart x).target) :
    present x (d a ⊤ m w) = linearDer (exterior E m) (present x w) := present_d hw

theorem regularize_equation (ha : a.Oriented) (A : Multiplier a n m) {S : Set X}
    (hs : IsCompact S) (hx : S ⊆ (a.chart x).target)
    (hu : ∀ i, tsupport (u i).val ⊆ S) (hv : ∀ i, tsupport (v i).val ⊆ S)
    (hcu : LocalCauchy μ l u) (hcv : LocalCauchy μ l v)
    (h : WeakZero μ l (fun i => present x (d a ⊤ m (A.act (u i)) - v i))) :
    Small μ (iter l) (fun z => d a ⊤ m (A.act (regularize μ x z.1 (u z.2))) - v z.2) := by
  obtain ⟨V,hV,hv',ht,h'⟩ := regularize_support (l := l) μ hs hx hu
  obtain ⟨C,hC,hc⟩ := A.chart_action hv' ht
  have he : WeakZero μ l (fun i =>
      linearDer (exterior E m) (fun z => C z (present x (u i) z)) - present x (v i)) := by
    have hh (i : ι) : present x (d a ⊤ m (A.act (u i)) - v i) =
        linearDer (exterior E m) (fun z => C z (present x (u i) z)) - present x (v i) := by
      rw [present_sub,present_divergence ((A.support _).trans ((hu i).trans hx)),
        hc _ ((hu i).trans hV)]
    simp_rw [hh] at h
    exact h
  have hK := hs.image_of_continuousOn ((a.chart x).symm.continuousOn.mono hx)
  have hd := smooth_divergence hC (exterior E m)
    (fun i => test_present ((hu i).trans hx)) (fun i => test_present ((hv i).trans hx))
    (hcu.to_chart hs hx hu) (hcv.to_chart hs hx hv) hK
    (fun i => support_present hs hx (hu i)) (fun i => support_present hs hx (hv i)) he
  refine small_of_supported ha hv' ht (h'.mono fun z hz => support_sub
    ((support_d _).trans ((A.support _).trans hz.2)) ((hv z.2).trans hV)) (hd.congr' ?_)
  filter_upwards [h'] with z hz
  rw [present_sub,present_divergence ((A.support _).trans (hz.2.trans ht)),
    hc _ hz.2,hz.1]

/-- The derivative tends to zero against compactly supported test
functions on each localized chart. -/
def WeaklyClosed (μ : Measure E) (l : Filter ι) (u : ι → Form a ⊤ n) : Prop :=
  ∀ (b : DeRham.Partition a) (x : X), tsupport (b.f x) ⊆ (a.chart x).target →
    WeakZero μ l (fun i => present x (part b x (d a ⊤ n (u i))))

theorem regularize_part (ha : a.Oriented) (A : Multiplier a n m)
    (hx : tsupport (b.f x) ⊆ (a.chart x).target) (hcu : LocalCauchy μ l u)
    (h : WeaklyClosed μ l (fun i => A.act (u i))) :
    Small μ (iter l) (fun z =>
      d a ⊤ m (A.act (regularize μ x z.1 (part b x (u z.2)))) -
        (comm b x m).act (A.act (u z.2))) := by
  refine regularize_equation (u := fun i => part b x (u i))
    (v := fun i => (comm b x m).act (A.act (u i))) (μ := μ) (l := l)
    ha A (isClosed_tsupport (b.f x)).isCompact hx
    (fun i => support_part b x (u i)) (fun i => comm_support b x (A.act (u i)))
    ((cut b x n).cauchy hcu) ((comm b x m).cauchy (A.cauchy hcu)) ?_
  have he (i : ι) :
      d a ⊤ m (A.act (part b x (u i))) - (comm b x m).act (A.act (u i)) =
        part b x (d a ⊤ m (A.act (u i))) := by
    rw [A.apply_part,comm_eq,sub_sub_cancel]
  simp_rw [he]
  exact h b x hx

def smooth (μ : Measure E) (b : DeRham.Partition a) (u : ι → Form a ⊤ n)
    (z : ℝ × ι) : Form a ⊤ n :=
  ∑ x ∈ b.indices, regularize μ x z.1 (part b x (u z.2))

omit [l.IsCountablyGenerated] in
theorem smooth_close (ha : a.Oriented) (hb : ∀ x, tsupport (b.f x) ⊆ (a.chart x).target)
    (hcu : LocalCauchy μ l u) :
    Small μ (iter l) (fun z => smooth μ b u z - u z.2) := by
  let w (x : X) (z : ℝ × ι) := regularize μ x z.1 (part b x (u z.2)) - part b x (u z.2)
  have he (z : ℝ × ι) : smooth μ b u z - u z.2 = ∑ x ∈ b.indices, w x z := by
    unfold w smooth
    rw [Finset.sum_sub_distrib,show ∑ x ∈ b.indices, part b x (u z.2) = u z.2 from part_sum b _]
  simp_rw [he]
  refine Small.sum b.indices w (fun x _ => ?_)
  exact regularize_small (u := fun i => part b x (u i)) ha (isClosed_tsupport _).isCompact
    (hb x) (fun _ => support_part _ _ _) ((cut b x n).cauchy hcu)

theorem smooth_d (ha : a.Oriented) (A : Multiplier a n m)
    (hb : ∀ x, tsupport (b.f x) ⊆ (a.chart x).target)
    (hcu : LocalCauchy μ l u) (h : WeaklyClosed μ l (fun i => A.act (u i))) :
    Small μ (iter l) (fun z => d a ⊤ m (A.act (smooth μ b u z))) := by
  let w (x : X) (z : ℝ × ι) :=
    d a ⊤ m (A.act (regularize μ x z.1 (part b x (u z.2)))) - (comm b x m).act (A.act (u z.2))
  have he (z : ℝ × ι) :
      d a ⊤ m (A.act (smooth μ b u z)) = ∑ x ∈ b.indices, w x z := by
    unfold w smooth
    rw [Finset.sum_sub_distrib,comm_sum,sub_zero,map_sum,map_sum]
  simp_rw [he]
  exact Small.sum b.indices w (fun x _ => regularize_part ha A (hb x) hcu h)

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
