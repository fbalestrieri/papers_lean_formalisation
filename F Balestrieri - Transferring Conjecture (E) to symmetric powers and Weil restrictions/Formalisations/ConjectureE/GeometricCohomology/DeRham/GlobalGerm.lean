import ConjectureE.GeometricCohomology.DeRham.ShiftMap

/-! # Representing smooth germs by global forms -/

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

theorem cutoff_near [T2Space X] (a : Atlas E X) (h : x ∈ U) :
    ∃ f : X → ℝ, SmoothScalar a f ∧ (f =ᶠ[𝓝 x] 1) ∧ tsupport f ⊆ U := by
  obtain ⟨g,hg,_,hx,hs⟩ := cutoff a h
  let f := fun y => Real.smoothTransition (2 * g y)
  refine ⟨f,?_,?_,?_⟩
  · intro y z hz
    exact Real.smoothTransition.contDiff.contDiffAt.comp z
      (contDiffAt_const.mul (hg _ _ hz))
  · have he := ((continuous_const (y := (2:ℝ))).mul hg.continuous).continuousAt (x := x)
    filter_upwards [he.eventually (lt_mem_nhds (show (1:ℝ) < 2 * g x by rw [hx]; norm_num))]
      with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  · apply Set.Subset.trans _ hs
    apply closure_mono
    intro y hy he
    exact hy (Real.smoothTransition.zero_of_nonpos (by rw [he,mul_zero]))

omit [FiniteDimensional ℝ E] in
theorem supported_act {f : X → ℝ} (hf : SmoothScalar a f) (hs : tsupport f ⊆ U)
    (w : Form a U n) : (fun y => f y • w.val y) ∈ Form a ⊤ n := by
  refine ⟨fun y hy => False.elim (hy True.intro),fun y z hz _ => ?_⟩
  by_cases h : a.chart y z ∈ U
  · exact Form.smooth (⟨_,hf.act w⟩ : Form a U n) y hz h
  have he := notMem_tsupport_iff_eventuallyEq.mp (mt (fun h => hs h) h)
  apply (contDiffAt_const (c := (0 : Alt E n))).congr_of_eventuallyEq
  filter_upwards [((a.chart y).continuousAt hz).tendsto.eventually he] with t ht
  rw [Atlas.inChart,ht,Pi.zero_apply,zero_smul]
  rfl

theorem global_germ [T2Space X] (w : Form a U n) (h : x ∈ U) :
    ∃ v : Form a ⊤ n, v.val =ᶠ[𝓝 x] w.val := by
  obtain ⟨f,hf,he,hs⟩ := cutoff_near a h
  refine ⟨⟨_,supported_act hf hs w⟩,?_⟩
  filter_upwards [he] with y hy
  rw [hy,Pi.one_apply,one_smul]

omit [FiniteDimensional ℝ E] in
theorem d_congr {u : Form a U n} {v : Form a V n} (hu : x ∈ U) (hv : x ∈ V)
    (h : u.val =ᶠ[𝓝 x] v.val) : (d a U n u).val =ᶠ[𝓝 x] (d a V n v).val := by
  filter_upwards [eventually_eventually_nhds.mpr h,U.isOpen.eventually_mem hu,
    V.isOpen.eventually_mem hv] with y hy hyu hyv
  rw [d_apply _ hyu,d_apply _ hyv]
  rw [← a.chart_centre y] at hy
  exact (Form.congr (a.centre_mem y) hy).extDeriv_eq

end DeRham

end
end ConjectureE.GeometricCohomology
