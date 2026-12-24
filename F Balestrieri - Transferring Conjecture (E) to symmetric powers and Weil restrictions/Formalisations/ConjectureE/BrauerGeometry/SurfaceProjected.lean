import ConjectureE.BrauerGeometry.SurfaceEstimate

/-! # Regularization of the anti-invariant part of a derivative -/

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

variable {n m k : ℕ} {X : TopCat.{0}} {a : Atlas (V) X} {w : Form a ⊤ 2}
    (h : Structure a w) {x y : X} {z : V}

namespace Structure
open MeasureTheory Topology Filter Metric Set Multiplier
open scoped Pointwise

variable {ι : Type} {l : Filter ι} {b : DeRham.Partition a}
    {μ : Measure (V)} [μ.IsAddHaarMeasure]

def defect : Multiplier a 2 2 where
  act := (h.spin 2).act - LinearMap.id
  coeff := fun _ _ => twist 2 - ContinuousLinearMap.id ℝ _
  smooth := fun _ _ _ => contDiffAt_const
  equation := by
    intro u x z hz
    change a.inChart ((h.spin 2).act u).val x z - a.inChart u.val x z = _
    rw [h.spin_chart _ hz]
    rfl

def projected := (twist 2 - ContinuousLinearMap.id ℝ _).comp (exterior (V) 1)

theorem present_projected [CompactSpace X] {u : Form a ⊤ 1} (hu : tsupport u.val ⊆ (a.chart x).target) :
    present x (h.defect.act (d a ⊤ 1 u)) = linearDer projected (present x u) := by
  have he := present_divergence hu
  funext z
  change _ = ((twist 2 - ContinuousLinearMap.id ℝ _) : A 2 →L[ℝ] A 2) (linearDer (exterior (V) 1) (present x u) z)
  rw [← he]
  by_cases hz : z ∈ (a.chart x).source
  · rw [present_mem _ hz,present_mem _ hz,h.defect.equation _ _ _ hz]
    rfl
  rw [present_zero _ hz,present_zero _ hz,map_zero]

variable [T2Space X] [CompactSpace X] [l.NeBot] [l.IsCountablyGenerated]
    {u : ι → Form a ⊤ n} {v : ι → Form a ⊤ 2}

theorem regularize_projected (D : Multiplier a n 1) {S : Set X}
    (hs : IsCompact S) (hx : S ⊆ (a.chart x).target)
    (hu : ∀ i, tsupport (u i).val ⊆ S) (hv : ∀ i, tsupport (v i).val ⊆ S)
    (hcu : LocalCauchy μ l u) (hcv : LocalCauchy μ l v)
    (hd : ∀ i, h.defect.act (d a ⊤ 1 (D.act (u i))) = v i) :
    Small μ (iter l) (fun z =>
      h.defect.act (d a ⊤ 1 (D.act (regularize μ x z.1 (u z.2)))) - v z.2) := by
  obtain ⟨W,hW,hv',ht,h'⟩ := regularize_support (l := l) μ hs hx hu
  obtain ⟨C,hC,hc⟩ := D.chart_action hv' ht
  have he : WeakZero μ l (fun i =>
      linearDer projected (fun z => C z (present x (u i) z)) - present x (v i)) := by
    have hh (i : ι) : linearDer projected (fun z => C z (present x (u i) z)) =
        present x (v i) := by
      rw [← hc _ ((hu i).trans hW),← h.present_projected ((D.support _).trans ((hu i).trans hx)),hd]
    intro φ _
    simp only [hh,sub_self,Pi.zero_apply,smul_zero,integral_zero]
    exact tendsto_const_nhds
  have hK := hs.image_of_continuousOn ((a.chart x).symm.continuousOn.mono hx)
  have he' := smooth_divergence hC projected
    (fun i => test_present ((hu i).trans hx)) (fun i => test_present ((hv i).trans hx))
    (hcu.to_chart hs hx hu) (hcv.to_chart hs hx hv) hK
    (fun i => support_present hs hx (hu i)) (fun i => support_present hs hx (hv i)) he
  refine small_of_supported h.holomorphic.oriented hv' ht (h'.mono fun z hz => support_sub
    ((h.defect.support _).trans ((support_d _).trans ((D.support _).trans hz.2)))
      ((hv z.2).trans hW)) (he'.congr' ?_)
  filter_upwards [h'] with z hz
  rw [present_sub,h.present_projected ((D.support _).trans (hz.2.trans ht)),
    hc _ hz.2,hz.1]

theorem projected_part (D : Multiplier a n 1)
    (hx : tsupport (b.f x) ⊆ (a.chart x).target) (hcu : LocalCauchy μ l u)
    (hd : ∀ i, h.defect.act (d a ⊤ 1 (D.act (u i))) = 0) :
    Small μ (iter l) (fun z =>
      h.defect.act (d a ⊤ 1 (D.act (regularize μ x z.1 (part b x (u z.2))))) -
        h.defect.act ((comm b x 1).act (D.act (u z.2)))) := by
  refine h.regularize_projected (u := fun i => part b x (u i))
    (v := fun i => h.defect.act ((comm b x 1).act (D.act (u i)))) (μ := μ) (l := l)
    D (isClosed_tsupport (b.f x)).isCompact hx (fun i => support_part b x (u i))
    (fun i => (h.defect.support _).trans (comm_support b x (D.act (u i))))
    ((cut b x n).cauchy hcu) (h.defect.cauchy ((comm b x 1).cauchy (D.cauchy hcu))) ?_
  intro i
  dsimp only
  rw [D.apply_part,comm_eq,map_sub,h.defect.apply_part,hd]
  have hz : part b x (0 : Form a ⊤ 2) = 0 := (cut b x 2).act.map_zero
  rw [hz,sub_zero]

theorem smooth_projected (D : Multiplier a n 1)
    (hb : ∀ x, tsupport (b.f x) ⊆ (a.chart x).target)
    (hcu : LocalCauchy μ l u) (hd : ∀ i, h.defect.act (d a ⊤ 1 (D.act (u i))) = 0) :
    Small μ (iter l) (fun z => h.defect.act (d a ⊤ 1 (D.act (smooth μ b u z)))) := by
  let t (x : X) (z : ℝ × ι) :=
    h.defect.act (d a ⊤ 1 (D.act (regularize μ x z.1 (part b x (u z.2))))) -
      h.defect.act ((comm b x 1).act (D.act (u z.2)))
  have he (z : ℝ × ι) :
      h.defect.act (d a ⊤ 1 (D.act (smooth μ b u z))) = ∑ x ∈ b.indices, t x z := by
    unfold t GeometricCohomology.Jet.Smoothing.smooth
    rw [Finset.sum_sub_distrib,← map_sum,← map_sum,← map_sum,← map_sum,comm_sum,map_zero,sub_zero]
  simp_rw [he]
  exact Small.sum b.indices t (fun x _ => h.projected_part D (hb x) hcu hd)

end Structure

end
end ConjectureE.BrauerGeometry.Surface
