import ConjectureE.GeometricCohomology.Jets.RegularizeEquation
import ConjectureE.GeometricCohomology.DeRham.Algebra

/-! # Alternating forms detected by wedge against complementary degree -/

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

open ContinuousAlternatingMap

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem top_ext (b : Basis (Fin n) ℝ E) {u v : Alt E n} (h : u b = v b) : u = v := by
  apply toAlternatingMap_injective
  rw [AlternatingMap.eq_smul_basis_det b u.toAlternatingMap,
    AlternatingMap.eq_smul_basis_det b v.toAlternatingMap]
  exact congrArg (· • b.det) h

omit [MeasurableSpace E] [BorelSpace E] in
theorem insert_trace (b : Basis (Fin k) ℝ E) (w : Alt E (n+1)) :
    ∑ i, Alt.insert (b.coord i).toContinuousLinearMap (w.curryLeft (b i)) = (n+1) • w := by
  have he : w.curryLeft = ∑ i, (b.coord i).toContinuousLinearMap.smulRight
      (w.curryLeft (b i)) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.sum_apply]
    have h := congrArg w.curryLeft (b.sum_repr x)
    rw [_root_.map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  have h := congrArg (Alt.raise E n) he
  rw [_root_.map_sum] at h
  exact h.symm.trans (alternatizeUncurryFin_curryLeft w)

omit [MeasurableSpace E] [BorelSpace E] in
theorem detect_insert (b : Basis (Fin k) ℝ E) (hn : n < k) {w : Alt E n}
    (h : ∀ α : E →L[ℝ] ℝ, Alt.insert α w = 0) : w = 0 := by
  have he (i : Fin k) : (b.coord i).toContinuousLinearMap (b i) = 1 := by
    change b.repr (b i) i = 1
    simp
  cases n with
  | zero =>
    let i : Fin k := ⟨0,hn⟩
    have hh := Alt.scalar_insert (b.coord i).toContinuousLinearMap w (b i)
    rw [h,he,one_smul] at hh
    exact hh.symm.trans rfl
  | succ n =>
    have hh (i : Fin k) :
        Alt.insert (b.coord i).toContinuousLinearMap (w.curryLeft (b i)) = w := by
      have hh := Alt.curry_insert (b.coord i).toContinuousLinearMap w (b i)
      rw [h,he,one_smul] at hh
      exact (sub_eq_zero.mp (hh.symm.trans rfl)).symm
    have ht := insert_trace b w
    simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at ht
    have hu : (k : ℝ) • w - ((n+1 : ℕ) : ℝ) • w = 0 := by
      rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,ht,sub_self]
    rw [← sub_smul] at hu
    exact (smul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hn.ne'))

omit [MeasurableSpace E] [BorelSpace E] in
theorem detect_wedge (b : Basis (Fin k) ℝ E) (hk : m + n = k) {w : Alt E n}
    (h : ∀ u : Alt E m, Alt.wedgeAt k u w hk b = 0) : w = 0 := by
  induction m generalizing n with
  | zero =>
    obtain rfl : k = n := by omega
    have he := h (scalar E 1)
    rw [Alt.wedge_scalar_left,(scalar E).symm_apply_apply,one_smul] at he
    exact top_ext b he
  | succ m ih =>
    apply detect_insert b (show n < k by omega)
    intro α
    apply ih (show m+(n+1)=k by omega)
    intro u
    obtain rfl : k = (m+n)+1 := by omega
    have he := h (Alt.insert α u)
    rw [Alt.insert_wedge_left _ _ _ (k := m+n)] at he
    rw [Alt.insert_wedge_right _ _ _ (k := m+n),smul_apply,he,smul_zero]

def wedgeEvaluation (b : Basis (Fin k) ℝ E) (hk : m + n = k) (v : Alt E m) :
    Alt E n →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.apply ℝ E ℝ b).comp (Alt.wedgeMap E m n k hk v)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem wedgeEvaluation_apply (b : Basis (Fin k) ℝ E) (hk : m + n = k) (v : Alt E m)
    (w : Alt E n) : wedgeEvaluation b hk v w = Alt.wedgeAt k v w hk b := rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem tendsto_of_wedge (b : Basis (Fin k) ℝ E) (hk : m + n = k) {u : ι → Alt E n}
    (h : ∀ v : Alt E m, Tendsto (fun i => Alt.wedgeAt k v (u i) hk b) l (𝓝 0)) :
    Tendsto u l (𝓝 0) := by
  let L : Alt E n →ₗ[ℝ] Alt E m → ℝ :=
    LinearMap.pi fun v => (wedgeEvaluation b hk v).toLinearMap
  have he : LinearMap.ker L = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    have hm := LinearMap.mem_ker.mp hw
    exact detect_wedge b hk (fun v => congrFun hm v)
  have hh := LinearMap.isClosedEmbedding_of_injective (f := L) he
  rw [hh.isEmbedding.tendsto_nhds_iff,_root_.map_zero]
  exact tendsto_pi_nhds.mpr h

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
