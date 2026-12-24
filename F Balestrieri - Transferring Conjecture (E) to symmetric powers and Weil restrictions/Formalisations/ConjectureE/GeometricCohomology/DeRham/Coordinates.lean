import ConjectureE.GeometricCohomology.DeRham.Forms
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Coordinates and smoothness of varying alternating forms -/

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

section Coordinates

variable {𝕜 T H : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {ι κ : Type}

def onBasis (b : Basis κ 𝕜 T) (H : Type) [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (ι : Type) :
    (T [⋀^ι]→L[𝕜] H) →ₗ[𝕜] ((ι → κ) → H) where
  toFun w v := w (b ∘ v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onBasis_injective [Finite ι] (b : Basis κ 𝕜 T) (H : Type)
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] :
    Function.Injective (onBasis b H ι) := by
  intro u v h
  exact ContinuousAlternatingMap.toAlternatingMap_injective
    (b.ext_alternating fun s _ => congrFun h s)

scoped instance finite_alt [Finite ι] [FiniteDimensional 𝕜 T] [FiniteDimensional 𝕜 H] :
    FiniteDimensional 𝕜 (T [⋀^ι]→L[𝕜] H) :=
  FiniteDimensional.of_injective _ (onBasis_injective (ι := ι) (finBasis 𝕜 T) H)

end Coordinates

theorem smooth_eval [FiniteDimensional ℝ F] {w : E → Alt F n} {v : E → Fin n → F}
    (hw : ContDiffAt ℝ ∞ w z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun t => w t (v t)) z := by
  let b := finBasis ℝ (Alt F n)
  have he (t : E) : w t (v t) = ∑ i, b.repr (w t) i * b i (v t) := by
    let l : Alt F n →ₗ[ℝ] ℝ := ⟨⟨fun u => u (v t),fun _ _ => rfl⟩,fun _ _ => rfl⟩
    change l (w t) = _
    conv => lhs;rw [← b.sum_repr (w t),map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul l _ _
  rw [funext he]
  exact ContDiffAt.sum fun i _ =>
    ((b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp z hw).mul
      ((b i).toContinuousMultilinearMap.contDiff.contDiffAt.comp z hv)

theorem smooth_alt [FiniteDimensional ℝ F] {w : E → Alt F n}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun t => w t v) z) : ContDiffAt ℝ ∞ w z := by
  let b := finBasis ℝ F
  let j := onBasis b ℝ (Fin n)
  obtain ⟨l,hl⟩ := j.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (onBasis_injective b ℝ))
  have he : l.toContinuousLinearMap ∘ (j ∘ w) = w :=
    funext fun t => DFunLike.congr_fun hl (w t)
  exact he ▸ l.toContinuousLinearMap.contDiff.contDiffAt.comp z
    (show ContDiffAt ℝ ∞ (j ∘ w) z from contDiffAt_pi.mpr fun s => h (b ∘ s))

theorem smooth_pull [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {w : F → Alt F n} {f : E → F} (hw : ContDiffAt ℝ ∞ w (f z)) (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (pull f w) z := by
  apply smooth_alt
  intro v
  apply smooth_eval (w := w ∘ f) (v := fun t => ⇑(fderiv ℝ f t) ∘ v) (hw.comp z hf)
  exact contDiffAt_pi.mpr fun _ => (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const

end DeRham

end
end ConjectureE.GeometricCohomology
