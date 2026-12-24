import ConjectureE.BrauerGeometry.SurfacePrimitive
import ConjectureE.BrauerGeometry.SurfaceKahler
import ConjectureE.GeometricCohomology.Jets.IntegratedEstimate
import ConjectureE.GeometricCohomology.Jets.CompactKernel

/-! # An integrated estimate for an exact two-form on a surface -/

namespace ConjectureE.BrauerGeometry.Surface
noncomputable section

open GeometricCohomology GeometricCohomology.Jet.Smoothing GeometricCohomology.DeRham TopologicalSpace Module
open scoped ComplexConjugate ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

local notation "V" => Fin 2 → ℂ
local notation "J" => Complex.I
local notation "A" n:arg => Alt (V) n
attribute [local instance] formGroup altGroup altSpace

variable {n m k : ℕ} {X : TopCat.{0}} {a : Atlas (V) X} {w : Form a ⊤ 2}
    (h : Structure a w) {x y : X} {z : V}

open Set Filter

theorem cost_smul (v u : A 2) (r : ℝ) :
    cost v (r • u) = r^2 * cost v u := by
  rw [cost,Alt.wedge_smul_right,map_smul,← smul_sub,norm_smul,norm_smul,mul_pow,
    mul_pow,Real.norm_eq_abs,sq_abs,cost,mul_add]

theorem negative_smul (u : A 2) (r : ℝ) :
    negative (r • u) = r^2 * negative u := by
  unfold negative
  rw [Alt.wedge_smul_left,Alt.wedge_smul_right,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem uniform_control {K : Set (V)} {f : (V) → A 2}
    (hc : IsCompact K) (hf : ContinuousOn f K)
    (hi : ∀ z ∈ K, ∀ u v, f z ![J • u,J • v] = f z ![u,v])
    (hp : ∀ z ∈ K, ∀ u, u ≠ 0 → 0 < f z ![u,J • u]) :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∀ z ∈ K, ∀ p : A 2, ‖p‖^2 ≤
      M * (negative p + C * cost (f z) p) := by
  have he : ContinuousOn (fun p : (V) × A 2 => f p.1) (K ×ˢ univ) :=
    hf.comp continuousOn_fst (fun _ hz => hz.1)
  have hw (g : (V) × A 2 → A 2) (hg : ContinuousOn g (K ×ˢ univ)) :
      ContinuousOn (fun p => Alt.wedgeAt 4 (g p) p.2) (K ×ˢ univ) :=
    ((Alt.wedgeMap (V) 2 2 4 rfl).continuous.comp_continuousOn hg).clm_apply continuousOn_snd
  let L : A 4 →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ (V) ℝ (complexBasis 2)
  exact kernel_control hc (fun _ => negative) (fun z => cost (f z))
    (L.continuous.comp_continuousOn (hw Prod.snd continuousOn_snd)).neg
    (((hw _ he).norm.pow 2).add
      ((((twist 2).continuous.comp_continuousOn continuousOn_snd).sub continuousOn_snd).norm.pow 2))
    (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun z hz => primitive_negative _ (hi z hz) (hp z hz))
    (fun _ _ => negative_smul) (fun _ _ => cost_smul _)

namespace Structure
local notation "β" => complexBasis 2
variable [CompactSpace X] [T2Space X] {ι : Type} {l : Filter ι}

include h in
theorem integral_exact (u : Form a ⊤ 1) :
    DeRham.integral h.holomorphic.oriented β
      (-(wedgeAt 4 (d a ⊤ 1 u) (d a ⊤ 1 u))) = 0 := by
  have he := stokes h.holomorphic.oriented β (wedgeAt 3 u (d a ⊤ 1 u))
  rw [d_wedge _ _ (k := 3),d_d,wedge_zero_right _ (m := 3) (k := 4) rfl,smul_zero,
    add_zero] at he
  rw [map_neg,he,neg_zero]

theorem small_d {u : ι → Form a ⊤ 1}
    (ht : Small (complexBasis 2).addHaar l (fun i => wedgeAt 4 w (d a ⊤ 1 (u i))))
    (hc : Small (complexBasis 2).addHaar l (fun i => (h.spin 2).act (d a ⊤ 1 (u i)) - d a ⊤ 1 (u i))) :
    Small (complexBasis 2).addHaar l (fun i => d a ⊤ 1 (u i)) := by
  apply integrated_estimate h.holomorphic.oriented ht hc (fun i => h.integral_exact (u i))
  intro x K hK hx
  obtain ⟨M,C,hM,hC,hb⟩ := uniform_control hK (chart_continuous w hx)
    (fun z hz => h.chart_invariant (hx hz)) (fun z hz => h.chart_positive (hx hz))
  refine ⟨M,C,hM,hC,fun i z hz => ?_⟩
  let v := d a ⊤ 1 (u i)
  have h₁ : a.inChart (-(wedgeAt 4 v v)).val x z =
      -(Alt.wedgeAt 4 (a.inChart v.val x z) (a.inChart v.val x z)) := by
    change -a.inChart (wedgeAt 4 v v).val x z = _
    rw [wedge_chart v v x rfl]
  have h₂ : a.inChart ((h.spin 2).act v - v).val x z =
      twist 2 (a.inChart v.val x z) - a.inChart v.val x z := by
    change a.inChart ((h.spin 2).act v).val x z - a.inChart v.val x z = _
    rw [h.spin_chart _ (hx hz)]
  rw [h₁,h₂,wedge_chart w v x rfl]
  exact hb z hz (a.inChart v.val x z)

end Structure

end
end ConjectureE.BrauerGeometry.Surface
