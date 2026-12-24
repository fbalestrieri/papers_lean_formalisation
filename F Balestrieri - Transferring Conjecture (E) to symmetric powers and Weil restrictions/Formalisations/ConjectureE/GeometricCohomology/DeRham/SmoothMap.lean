import ConjectureE.GeometricCohomology.DeRham.Products

/-! # Coordinate expressions of smooth maps and their differentials -/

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

abbrev mapInChart (a : Atlas E X) (b : Atlas F Y) (f : X ⟶ Y) (x : X) (y : Y) :=
  (b.chart y).symm ∘ f ∘ a.chart x

def SmoothMap (a : Atlas E X) (b : Atlas F Y) (f : X ⟶ Y) : Prop :=
  ∀ x y z, z ∈ (a.chart x).source → f (a.chart x z) ∈ (b.chart y).target →
    ContDiffAt ℝ ∞ (mapInChart a b f x y) z

namespace SmoothMap

theorem diff_source (h : SmoothMap a b f) (hz : z ∈ (a.chart x).source)
    (ht : a.chart x z ∈ (a.chart t).target) (hy : f (a.chart x z) ∈ (b.chart y).target) :
    fderiv ℝ (mapInChart a b f x y) z =
      (fderiv ℝ (mapInChart a b f t y) (a.transition x t z)).comp
        (fderiv ℝ (a.transition x t) z) := by
  have he : mapInChart a b f x y =ᶠ[𝓝 z] mapInChart a b f t y ∘ a.transition x t := by
    filter_upwards [((a.chart x).continuousAt hz).tendsto.eventually
      ((a.chart t).open_target.eventually_mem ht)] with v hv
    exact congrArg ((b.chart y).symm ∘ f) (a.change_chart hv).symm
  rw [he.fderiv_eq]
  exact fderiv_comp _ ((h t y _ (a.change_mem ht)
    ((a.change_chart ht).symm ▸ hy)).differentiableAt (by simp))
    ((a.smooth x t z hz ht).differentiableAt (by simp))

theorem image_chart (hy : f (a.chart x z) ∈ (b.chart y).target) :
    b.chart y (mapInChart a b f x y z) = f (a.chart x z) :=
  (b.chart y).right_inv hy

theorem image_near (hz : z ∈ (a.chart x).source)
    (hy : f (a.chart x z) ∈ (b.chart y).target) :
    ∀ᶠ v in 𝓝 z, f (a.chart x v) ∈ (b.chart y).target :=
  (f.hom.continuous.continuousAt.comp ((a.chart x).continuousAt hz)).tendsto.eventually
    ((b.chart y).open_target.eventually_mem hy)

theorem diff_target (h : SmoothMap a b f) (hz : z ∈ (a.chart x).source)
    (hy : f (a.chart x z) ∈ (b.chart y).target) {w : Y} (hw : f (a.chart x z) ∈ (b.chart w).target) :
    fderiv ℝ (mapInChart a b f x w) z =
      (fderiv ℝ (b.transition y w) (mapInChart a b f x y z)).comp
        (fderiv ℝ (mapInChart a b f x y) z) := by
  have he : mapInChart a b f x w =ᶠ[𝓝 z] b.transition y w ∘ mapInChart a b f x y :=
    (image_near hz hy).mono fun _ hv => congrArg (b.chart w).symm (image_chart hv).symm
  rw [he.fderiv_eq]
  exact fderiv_comp _ ((b.smooth y w _ ((b.chart y).map_target hy)
    ((image_chart hy).symm ▸ hw)).differentiableAt (by simp))
    ((h x y z hz hy).differentiableAt (by simp))

end SmoothMap
end DeRham

end
end ConjectureE.GeometricCohomology
