import ConjectureE.GeometricCohomology.DeRham.SmoothMap

/-! # Pullback of smooth forms -/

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

variable {a : Atlas E X} {U V W : Opens X} {x t : X} {y : Y} {z : E}

variable {b : Atlas F Y} {c : Atlas G Z} {f : X ⟶ Y} {g : Y ⟶ Z}

def tangent (a : Atlas E X) (b : Atlas F Y) (f : X ⟶ Y) (x : X) : E →L[ℝ] F :=
  fderiv ℝ (mapInChart a b f x (f x)) (a.centre x)

def rawPull (a : Atlas E X) (b : Atlas F Y) (f : X ⟶ Y) (w : Y → Alt F n) (x : X) :
    Alt E n :=
  (w (f x)).compContinuousLinearMap (tangent a b f x)

theorem rawPull_chart (h : SmoothMap a b f) (w : Y → Alt F n)
    (hz : z ∈ (a.chart x).source) (hy : f (a.chart x z) ∈ (b.chart y).target) :
    a.inChart (rawPull a b f w) x z = pull (mapInChart a b f x y) (b.inChart w y) z := by
  let t := a.chart x z
  have he : (tangent a b f t).comp (fderiv ℝ (a.transition x t) z) =
      (fderiv ℝ (b.transition y (f t)) (mapInChart a b f x y z)).comp
        (fderiv ℝ (mapInChart a b f x y) z) :=
    (h.diff_source hz (a.mem t) (b.mem (f t))).symm.trans (h.diff_target hz hy (b.mem (f t)))
  rw [Atlas.inChart,rawPull,pull,Atlas.inChart,SmoothMap.image_chart hy]
  exact congrArg (w (f t)).compContinuousLinearMap he

theorem rawPull_near (h : SmoothMap a b f) (w : Y → Alt F n)
    (hz : z ∈ (a.chart x).source) (hy : f (a.chart x z) ∈ (b.chart y).target) :
    a.inChart (rawPull a b f w) x =ᶠ[𝓝 z] pull (mapInChart a b f x y) (b.inChart w y) :=
  (((a.chart x).open_source.eventually_mem hz).and (SmoothMap.image_near hz hy)).mono
    fun _ hv => rawPull_chart h w hv.1 hv.2

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem rawPull_mem (h : SmoothMap a b f) (w : Form b ⊤ n) :
    rawPull a b f w.val ∈ Form a ⊤ n := by
  refine ⟨fun _ h => False.elim (h True.intro),fun x z hz _ => ?_⟩
  let y := f (a.chart x z)
  have he := Form.smooth w y ((b.chart y).map_target (b.mem y)) True.intro
  exact (smooth_pull (f := mapInChart a b f x y) (z := z) he (h x y z hz (b.mem y))).congr_of_eventuallyEq
    (rawPull_near h w.val hz (b.mem y))

def pullback (h : SmoothMap a b f) (n : ℕ) : Form b ⊤ n →ₗ[ℝ] Form a ⊤ n where
  toFun w := ⟨_,rawPull_mem h w⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullback_apply (h : SmoothMap a b f) (w : Form b ⊤ n) (x : X) :
    (pullback h n w).val x = (w.val (f x)).compContinuousLinearMap (tangent a b f x) := rfl

theorem pullback_chart (h : SmoothMap a b f) (w : Form b ⊤ n)
    (hz : z ∈ (a.chart x).source) (hy : f (a.chart x z) ∈ (b.chart y).target) :
    a.inChart (pullback h n w).val x z =
      pull (mapInChart a b f x y) (b.inChart w.val y) z := rawPull_chart h _ hz hy

theorem pullback_d (h : SmoothMap a b f) (w : Form b ⊤ n) :
    pullback h (n+1) (d b ⊤ n w) = d a ⊤ n (pullback h n w) := by
  apply Form.ext
  intro x hx
  let z := a.centre x
  let y := f (a.chart x z)
  have hz : z ∈ (a.chart x).source := a.centre_mem x
  have hy : f (a.chart x z) ∈ (b.chart y).target := b.mem y
  rw [← a.inChart_centre (pullback h (n+1) _).val x,pullback_chart h _ hz hy,
    d_apply _ hx]
  change _ = extDeriv (a.inChart (rawPull a b f w.val) x) z
  rw [(rawPull_near h w.val hz hy).extDeriv_eq,pull,d_chart w (z := mapInChart a b f x y z) ((b.chart y).map_target hy) True.intro]
  exact (extDeriv_pullback ((Form.smooth w y (z := mapInChart a b f x y z) ((b.chart y).map_target hy)
    True.intro).differentiableAt (by simp)) (h _ _ _ hz hy) smooth_two).symm

end DeRham

end
end ConjectureE.GeometricCohomology
