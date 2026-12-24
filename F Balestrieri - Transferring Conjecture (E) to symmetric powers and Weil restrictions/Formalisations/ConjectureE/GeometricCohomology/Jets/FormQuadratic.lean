import ConjectureE.GeometricCohomology.Jets.LocalIntegral
import ConjectureE.GeometricCohomology.Jets.CompactQuadratic

/-! # Local square control by a positive wedge pairing -/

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

/-- A fibrewise positive definite form given by a smooth linear operator
taking values in the complementary degree. -/
structure Positive (A : Multiplier a n m) (β : Basis (Fin k) ℝ E) (hk : n + m = k) : Prop where
  symmetric : ∀ (x : X) (v w : Alt E n),
    Alt.wedgeAt k v (A.coeff x (a.centre x) w) hk =
      Alt.wedgeAt k w (A.coeff x (a.centre x) v) hk
  positive : ∀ (x : X) (z : E), z ∈ (a.chart x).source → ∀ v : Alt E n, v ≠ 0 →
    0 < Alt.wedgeAt k v (A.coeff x z v) hk β

variable {A : Multiplier a n m} {β : Basis (Fin k) ℝ E} {hk : n + m = k}
    {K : Set E} [T2Space X] [CompactSpace X]

def metric (ha : a.Oriented) (A : Multiplier a n m) (β : Basis (Fin k) ℝ E) (hk : n + m = k) :
    Form a ⊤ n →ₗ[ℝ] Form a ⊤ n →ₗ[ℝ] ℝ where
  toFun u := (DeRham.integral ha β).comp ((wedgeLinear k a ⊤ n m hk u).comp A.act)
  map_add' u v := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
  map_smul' t v := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply]

theorem metric_apply (ha : a.Oriented) (u v : Form a ⊤ n) :
    metric ha A β hk u v = DeRham.integral ha β (wedgeAt k u (A.act v) hk) := rfl

namespace Positive

theorem symm (h : Positive A β hk) (ha : a.Oriented) (u v : Form a ⊤ n) :
    metric ha A β hk u v = metric ha A β hk v u := by
  rw [metric_apply,metric_apply]
  congr 1
  apply Subtype.ext
  funext x
  rw [wedgeAt_apply,wedgeAt_apply,A.value,A.value,h.symmetric]

omit [CompactSpace X] [T2Space X] [MeasurableSpace E] [BorelSpace E] in
theorem nonneg (h : Positive A β hk) (u : Form a ⊤ n) (x : X) :
    0 ≤ (wedgeAt k u (A.act u) hk).val x β := by
  rw [wedgeAt_apply,A.value]
  by_cases hu : u.val x = 0
  · rw [hu,Alt.wedge_zero_left]
    exact le_rfl
  exact (h.positive x _ (a.centre_mem x) _ hu).le

theorem metric_nonneg (h : Positive A β hk) (ha : a.Oriented) (u : Form a ⊤ n) :
    0 ≤ metric ha A β hk u u := DeRham.integral_nonneg ha β (h.nonneg u)

omit [CompactSpace X] [T2Space X] [MeasurableSpace E] [BorelSpace E] in
theorem coercive (h : Positive A β hk) (hc : IsCompact K) (hx : K ⊆ (a.chart x).source) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K, ∀ v : Alt E n, ‖v‖^2 ≤
      B * Alt.wedgeAt k v (A.coeff x z v) hk β := by
  let Q := fun z (v : Alt E n) => Alt.wedgeAt k v (A.coeff x z v) hk β
  have ht : ContinuousOn (fun p : E × Alt E n => A.coeff x p.1) (K ×ˢ univ) :=
    fun p hp => ((A.smooth x p.1 (hx hp.1)).continuousAt.comp
      continuous_fst.continuousAt).continuousWithinAt
  have hw : ContinuousOn (fun p : E × Alt E n => Alt.wedgeMap E n m k hk p.2)
      (K ×ˢ univ) := continuousOn_const.clm_apply continuous_snd.continuousOn
  have hq : ContinuousOn (fun p : E × Alt E n => Q p.1 p.2) (K ×ˢ univ) :=
    ((ContinuousAlternatingMap.apply ℝ E ℝ β).continuous.comp_continuousOn
      (hw.clm_apply (ht.clm_apply continuous_snd.continuousOn)))
  refine compact_positive hc Q hq (fun z hz => h.positive x z (hx hz)) ?_
  intro z _ v t
  unfold Q
  rw [map_smul,Alt.wedge_smul_left,Alt.wedge_smul_right,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]

theorem local_le_metric (h : Positive A β hk) (ha : a.Oriented)
    (hc : IsCompact K) (hx : K ⊆ (a.chart x).source) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : Form a ⊤ n,
      localSquare β.addHaar x K w ≤ B * metric ha A β hk w w := by
  obtain ⟨B,hB,he⟩ := h.coercive hc hx
  refine ⟨B,hB,fun w => ?_⟩
  let g := wedgeAt k w (A.act w) hk
  have ht : ContinuousOn (fun z => a.inChart g.val x z β) K :=
    (ContinuousAlternatingMap.apply ℝ E ℝ β).continuous.comp_continuousOn (chart_continuous g hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (local_integral_le ha β hc hx
    (show ∀ y, 0 ≤ g.val y β from h.nonneg w)) hB.le)
  rw [← integral_const_mul]
  apply setIntegral_mono_on (chart_integrable _ hc hx)
    ((ht.integrableOn_compact hc).const_mul _) hc.measurableSet
  intro z hz
  dsimp only [g]
  rw [wedge_chart _ _ _ hk]
  dsimp only
  rw [A.equation _ _ _ (hx hz)]
  exact he z hz _

theorem small (h : Positive A β hk) (ha : a.Oriented) {u : ι → Form a ⊤ n}
    (hu : Tendsto (fun i => metric ha A β hk (u i) (u i)) l (𝓝 0)) :
    Small β.addHaar l u := by
  intro x K hc hx
  obtain ⟨B,_,hB⟩ := h.local_le_metric ha hc hx
  have he := hu.const_mul B
  rw [mul_zero] at he
  exact squeeze_zero (fun _ => local_nonneg _ _ _ _) (fun i => hB (u i)) he

end Positive

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
