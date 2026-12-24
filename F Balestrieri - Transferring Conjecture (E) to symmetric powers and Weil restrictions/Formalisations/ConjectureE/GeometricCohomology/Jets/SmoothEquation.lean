import ConjectureE.GeometricCohomology.Jets.SquareLimits

/-! # Local square convergence for first-order weak differential equations -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 230000
set_option maxRecDepth 3500

namespace Smoothing

open MeasureTheory Topology Filter Metric Set
open scoped ContDiff Convolution Topology
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

variable {ι H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {u : ι → E → F} {v : ι → E → G} {S : Set E} [CompleteSpace F] [CompleteSpace G]

theorem smooth_equation (L : (E →L[ℝ] F) →L[ℝ] G)
    (hu : ∀ i, Test (u i)) (hv : ∀ i, Test (v i))
    (hcu : CauchySquare μ l u) (hcv : CauchySquare μ l v)
    (hs : IsCompact S) (hu' : ∀ i, tsupport (u i) ⊆ S) (hv' : ∀ i, tsupport (v i) ⊆ S)
    (h : WeakZero μ l (fun i => linearDer L (u i) - v i)) :
    Tendsto (fun z : ℝ × ι => square μ
      (linearDer L (average μ (kernel μ z.1) (u z.2)) - v z.2)) (iter l) (𝓝 0) := by
  let R (z : ℝ × ι) := average μ (kernel μ z.1) (linearDer L (u z.2) - v z.2)
  have he : Tendsto (fun z => square μ (R z)) (iter l) (𝓝 0) := by
    apply tendsto_iter
    intro r hr
    dsimp only [R]
    exact weak_convolution (μ := μ) (l := l) (u := u) (v := v) L (kernel_test μ hr) hu hv hcu hcv hs hu' hv' h
  refine tendsto_square_sum (C := 1) (D := 1) ?_ ?_ ?_ he (hcv.smooth hv)
  · filter_upwards [iter_pos l] with z hz
    intro x
    have hw := kernel_test μ hz
    unfold R
    rw [hw.average_sub ((hu _).lin_der L) (hv _),hw.average_der (hu _),one_mul,one_mul]
    simpa only [Pi.sub_apply] using norm_sub_le_norm_sub_add_norm_sub
      (linearDer L (average μ (kernel μ z.1) (u z.2)) x)
      (average μ (kernel μ z.1) (v z.2) x) (v z.2 x)
  · filter_upwards [iter_pos l] with z hz
    exact (kernel_test μ hz).avg (((hu _).lin_der L).sub (hv _))
  filter_upwards [iter_pos l] with z hz
  exact ((kernel_test μ hz).avg (hv _)).sub (hv _)

/-- Friedrichs smoothing for a first-order differential operator in
divergence form. No bound on the derivatives of the input is assumed. -/
theorem smooth_divergence [CompleteSpace H]
    {A : E → F →L[ℝ] H} (hA : Test A) (L : (E →L[ℝ] H) →L[ℝ] G)
    (hu : ∀ i, Test (u i)) (hv : ∀ i, Test (v i))
    (hcu : CauchySquare μ l u) (hcv : CauchySquare μ l v)
    (hs : IsCompact S) (hu' : ∀ i, tsupport (u i) ⊆ S) (hv' : ∀ i, tsupport (v i) ⊆ S)
    (h : WeakZero μ l (fun i => linearDer L (fun x => A x (u i x)) - v i)) :
    Tendsto (fun z : ℝ × ι => square μ
      (linearDer L (fun x => A x (average μ (kernel μ z.1) (u z.2) x)) - v z.2))
      (iter l) (𝓝 0) := by
  let R (i : ι) (x : E) := A x (u i x)
  have ht (i : ι) : Test (R i) := (hu i).action hA.smooth
  have hr (i : ι) : tsupport (R i) ⊆ S := by
    refine Subset.trans (closure_mono ?_) (hu' i)
    intro x hx he
    exact hx (by simp [R,he])
  have he := smooth_equation L ht hv (hcu.action hu hA) hcv hs hr hv' h
  refine tendsto_square_sum (C := ‖L‖) (D := 1) ?_ ?_ ?_ (hcu.friedrichs hu hA) he
  · filter_upwards with z
    intro x
    rw [one_mul]
    have hi : (linearDer L (fun y => A y (average μ (kernel μ z.1) (u z.2) y)) - v z.2) x =
        L (error μ (kernel μ z.1) A (u z.2) x) +
        (linearDer L (average μ (kernel μ z.1) (R z.2)) - v z.2) x := by
      simp only [linearDer,error,R,Pi.sub_apply,map_sub]
      abel
    rw [hi]
    exact (norm_add_le _ _).trans (add_le_add_left (L.le_opNorm _) _)
  · filter_upwards [iter_pos l] with z hz
    exact error_test (kernel_test μ hz) hA (hu _)
  filter_upwards [iter_pos l] with z hz
  exact (((kernel_test μ hz).avg (ht _)).lin_der L).sub (hv _)

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
