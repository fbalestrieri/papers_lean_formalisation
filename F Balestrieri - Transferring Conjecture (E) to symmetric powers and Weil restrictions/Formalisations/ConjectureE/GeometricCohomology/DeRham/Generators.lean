import ConjectureE.GeometricCohomology.DeRham.Left

/-! # Decomposing alternating forms into exterior products -/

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

namespace Alt

open ContinuousAlternatingMap
variable {u v : Alt E n} {α β : E →L[ℝ] ℝ} {k : ℕ}

theorem wedge_zero_left (v : Alt E m) (h : n + m = k := by omega) :
    wedgeAt k (0 : Alt E n) v h = 0 :=
  _root_.map_zero ((wedgeMap E n m k h).flip v)

theorem wedge_zero_right (u : Alt E n) (h : n + m = k := by omega) :
    wedgeAt k u (0 : Alt E m) h = 0 :=
  _root_.map_zero (wedgeMap E n m k h u)

theorem wedge_smul_left (c : ℝ) (u : Alt E n) (v : Alt E m) (h : n + m = k := by omega) :
    wedgeAt k (c • u) v h = c • wedgeAt k u v h :=
  map_smul ((wedgeMap E n m k h).flip v) c u

theorem wedge_smul_right (c : ℝ) (u : Alt E n) (v : Alt E m) (h : n + m = k := by omega) :
    wedgeAt k u (c • v) h = c • wedgeAt k u v h :=
  map_smul (wedgeMap E n m k h u) c v

theorem wedge_add_left (u w : Alt E n) (v : Alt E m) (h : n + m = k := by omega) :
    wedgeAt k (u+w) v h = wedgeAt k u v h + wedgeAt k w v h :=
  map_add ((wedgeMap E n m k h).flip v) u w

theorem wedge_add_right (u : Alt E n) (v w : Alt E m) (h : n + m = k := by omega) :
    wedgeAt k u (v+w) h = wedgeAt k u v h + wedgeAt k u w h :=
  map_add (wedgeMap E n m k h u) v w

theorem wedge_sub_left (u w : Alt E n) (v : Alt E m) (h : n + m = k := by omega) :
    wedgeAt k (u-w) v h = wedgeAt k u v h - wedgeAt k w v h :=
  map_sub ((wedgeMap E n m k h).flip v) u w

theorem wedge_sum_left {ι : Type} [Fintype ι] (u : ι → Alt E n) (v : Alt E m)
    (h : n + m = k := by omega) :
    wedgeAt k (∑ i, u i) v h = ∑ i, wedgeAt k (u i) v h :=
  _root_.map_sum ((wedgeMap E n m k h).flip v) u Finset.univ

theorem wedge_sum_right {ι : Type} [Fintype ι] (u : Alt E n) (v : ι → Alt E m)
    (h : n + m = k := by omega) :
    wedgeAt k u (∑ i, v i) h = ∑ i, wedgeAt k u (v i) h :=
  _root_.map_sum (wedgeMap E n m k h u) v Finset.univ

theorem insert_smul (α : E →L[ℝ] ℝ) (c : ℝ) (u : Alt E n) :
    insert α (c • u) = c • insert α u :=
  map_smul (insertL α n) c u

theorem insert_sum {ι : Type} [Fintype ι] (α : E →L[ℝ] ℝ) (u : ι → Alt E n) :
    insert α (∑ i, u i) = ∑ i, insert α (u i) :=
  _root_.map_sum (insertL α n) u Finset.univ

theorem curry_sum {ι : Type} [Fintype ι] (u : ι → Alt E (n+1)) (x : E) :
    (∑ i, u i).curryLeft x = ∑ i, (u i).curryLeft x := by
  let c : Alt E (n+1) →L[ℝ] E →L[ℝ] Alt E n := curryLeftLI.toContinuousLinearMap
  change c (∑ i, u i) x = _
  rw [_root_.map_sum,ContinuousLinearMap.sum_apply]
  rfl

theorem wedge_scalar_left (u : Alt E 0) (v : Alt E m) :
    wedgeAt m u v = (scalar E).symm u • v := rfl

variable [FiniteDimensional ℝ E]

theorem rank_one (L : E →L[ℝ] F) :
    ∃ (α : Fin (finrank ℝ E) → E →L[ℝ] ℝ) (u : Fin (finrank ℝ E) → F),
      L = ∑ i, (α i).smulRight (u i) := by
  let b := finBasis ℝ E
  refine ⟨fun i => (b.coord i).toContinuousLinearMap,fun i => L (b i),?_⟩
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.sum_apply]
  have h := congrArg L (b.sum_repr x)
  rw [_root_.map_sum] at h
  simp only [map_smul] at h
  exact h.symm

theorem decompose (w : Alt E (n+1)) :
    ∃ (α : Fin (finrank ℝ E) → E →L[ℝ] ℝ) (u : Fin (finrank ℝ E) → Alt E n),
      w = ∑ i, insert (α i) (u i) := by
  let c : ℝ := ((n+1 : ℕ) : ℝ)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  obtain ⟨α,u,hu⟩ := rank_one (c⁻¹ • w.curryLeft)
  refine ⟨α,u,?_⟩
  have he : raise E n w.curryLeft = c • w :=
    (alternatizeUncurryFin_curryLeft w).trans (Nat.cast_smul_eq_nsmul ℝ _ _).symm
  have h := congrArg (raise E n) hu
  rw [map_smul,he,inv_smul_smul₀ hc,_root_.map_sum] at h
  exact h

end Alt
end DeRham

end
end ConjectureE.GeometricCohomology
