import ConjectureE.GeometricCohomology.Jets.FormMultiplier
import ConjectureE.GeometricCohomology.Jets.Minimum

/-! # Functoriality and local bounds for Cauchy nets of forms -/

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

variable {κ : Type} {t : Filter κ} {u v : ι → Form a ⊤ n}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem Small.comp (hu : Small μ l u) {φ : κ → ι} (h : Tendsto φ t l) :
    Small μ t (u ∘ φ) :=
  fun x K hc hx => (hu x K hc hx).comp h

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Small.neg (hu : Small μ l u) : Small μ l (fun i => -u i) := by
  intro x K hc hx
  apply (hu x K hc hx).congr
  intro i
  apply setIntegral_congr_fun hc.measurableSet
  intro z _
  change ‖a.inChart (u i).val x z‖ ^ 2 = ‖-a.inChart (u i).val x z‖ ^ 2
  rw [norm_neg]

omit [FiniteDimensional ℝ E] in
theorem Small.sub (hu : Small μ l u) (hv : Small μ l v) : Small μ l (fun i => u i - v i) := by
  simp_rw [sub_eq_add_neg]
  exact hu.add hv.neg

theorem curry_transfer {φ : κ → ι} (h : Tendsto φ t l) :
    Tendsto (fun p : κ × κ => (φ p.1,φ p.2)) (t.curry t) (l.curry l) := by
  refine tendsto_def.mpr (fun s hs => ?_)
  rw [mem_curry_iff] at hs ⊢
  let q := fun i j : ι => (i,j) ∈ s
  have he : ∀ᶠ i in t, ∀ᶠ j in l, q (φ i) j := h.eventually (p := fun i => ∀ᶠ j in l, q i j) hs
  exact he.mono (fun i hi => h.eventually (p := q (φ i)) hi)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem LocalCauchy.comp (hu : LocalCauchy μ l u) {φ : κ → ι} (h : Tendsto φ t l) :
    LocalCauchy μ t (u ∘ φ) := by
  unfold LocalCauchy at hu ⊢
  let ψ := fun p : κ × κ => (φ p.1,φ p.2)
  have he : (fun p : κ × κ => (u ∘ φ) p.1 - (u ∘ φ) p.2) =
      (fun p : ι × ι => u p.1 - u p.2) ∘ ψ := by
    funext p
    rfl
  rw [he]
  exact hu.comp (curry_transfer h)

omit [FiniteDimensional ℝ E] in
theorem LocalCauchy.perturb (hu : LocalCauchy μ l u) (hv : Small μ l (fun i => v i - u i)) :
    LocalCauchy μ l v := by
  have he := (hv.comp (first_factor l l)).sub (hv.comp (second_factor l l))
  unfold LocalCauchy at hu ⊢
  have hh := hu.add he
  convert hh using 1
  funext i
  dsimp only [Function.comp_apply]
  abel

theorem curry_nontrivial (l : Filter ι) (t : Filter κ) [l.NeBot] [t.NeBot] :
    (l.curry t).NeBot := by
  constructor
  intro h
  have he : ∀ᶠ _ in l.curry t, False := by rw [h]; exact eventually_bot
  rw [eventually_curry_iff] at he
  exact he.exists.choose_spec.exists.choose_spec

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
