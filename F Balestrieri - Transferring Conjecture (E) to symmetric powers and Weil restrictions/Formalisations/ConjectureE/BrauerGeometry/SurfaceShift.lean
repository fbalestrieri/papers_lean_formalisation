import ConjectureE.BrauerGeometry.SurfaceClosedLimit

/-! # Subtracting a locally closed form before taking a limit -/

namespace ConjectureE.BrauerGeometry.Surface
noncomputable section

open GeometricCohomology GeometricCohomology.Jet.Smoothing GeometricCohomology.DeRham TopologicalSpace Module
open scoped ComplexConjugate ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

local notation "V" => Fin 2 → ℂ
local notation "A" n:arg => Alt (V) n
attribute [local instance] formGroup altGroup altSpace

variable {n m k : ℕ} {X : TopCat.{0}} {a : Atlas (V) X} {w : Form a ⊤ 2}
    (h : Structure a w) {x y : X} {z : V}

namespace Structure
open Filter Topology
local notation "ν" => Module.Basis.addHaar (complexBasis 2)

open Limits Regularity MeasureTheory Multiplier
variable {ι : Type} {l : Filter ι} {u v : ι → Form a ⊤ 1} {t p : Form a ⊤ 1}

theorem closed_neg {f : (V) → A 1} (he : extDeriv f z = 0) : extDeriv (-f) z = 0 := by
  rw [← neg_one_smul ℝ f,extDeriv_smul,he,smul_zero]

theorem closed_diff {f g : (V) → A 1} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) (he : extDeriv f z = 0) (hd : extDeriv g z = 0) :
    extDeriv (f - g) z = 0 := by
  have h' : DifferentiableAt ℝ (-g) z := hg.neg.differentiableAt (by simp)
  rw [sub_eq_add_neg,extDeriv_add (hf.differentiableAt (by simp)) h',he,closed_neg hd,zero_add]

theorem closed_chart (hp : d a ⊤ 1 p = 0) (hz : z ∈ (a.chart x).source) :
    extDeriv (a.inChart p.val x) z = 0 := by
  rw [← d_chart p hz trivial,hp]
  rfl

theorem local_diff (ht : LocalPair t) (hp : d a ⊤ 1 p = 0) : LocalPair (t - p) := by
  intro x
  obtain ⟨P,Q,H⟩ := ht x
  refine ⟨P - a.inChart p.val x,Q,fun z hz => ?_⟩
  obtain ⟨hP,hQ,he,hd,ha⟩ := H z hz
  have hc := Form.smooth p x hz trivial
  refine ⟨hP.sub hc,hQ,closed_diff hP hc he (closed_chart hp hz),hd,?_⟩
  change a.inChart t.val x z - a.inChart p.val x z = P z - a.inChart p.val x z + twist 1 (Q z)
  rw [ha]
  abel

theorem local_spin (ht : LocalPair t) : LocalPair ((h.spin 1).act t) := by
  intro x
  obtain ⟨P,Q,H⟩ := ht x
  refine ⟨-Q,P,fun z hz => ?_⟩
  obtain ⟨hP,hQ,he,hd,ha⟩ := H z hz
  refine ⟨hQ.neg,hP,closed_neg hd,he,?_⟩
  rw [h.spin_chart t hz,ha,map_add,twist_sq,add_comm]
  rfl

theorem shifted_sequence (hu : LocalCauchy ν l u) (hd : ∀ i, d a ⊤ 1 (u i) = 0)
    {P : (V) → A 1} (hs : ∀ z ∈ (a.chart x).source, ContDiffAt ℝ ∞ P z)
    (he : ∀ z ∈ (a.chart x).source, extDeriv P z = 0) :
    Limits.Sequence ν l (a.chart x).source (fun i => a.inChart (u i).val x - P) := by
  refine ⟨fun i z hz => (Form.smooth (u i) x hz trivial).sub (hs z hz),?_,?_⟩
  · intro K hc hx
    apply (hu x _ hc hx).congr
    intro i
    apply setIntegral_congr_fun hc.measurableSet
    intro z _
    dsimp only
    rw [sub_sub_sub_cancel_right]
    rfl
  intro K hc hx
  apply (tendsto_const_nhds (x := (0:ℝ))).congr
  intro i
  have hz0 : (∫ _ in K, (0:ℝ) ∂ν) = 0 := by simp
  rw [← hz0]
  apply setIntegral_congr_fun hc.measurableSet
  intro z hz
  have h₀ := closed_diff (Form.smooth (u i) x (hx hz) trivial) (hs z (hx hz))
    (closed_chart (hd i) (hx hz)) (he z (hx hz))
  simp [h₀]

theorem shifted_limit [CompactSpace X] [T2Space X] [l.NeBot]
    (ht : LocalPair t) (hu : LocalCauchy ν l u) (hv : LocalCauchy ν l v)
    (hdu : ∀ i, d a ⊤ 1 (u i) = 0) (hdv : ∀ i, d a ⊤ 1 (v i) = 0)
    (he : Small ν l (fun i => t - v i + (h.spin 1).act (u i))) :
    ∃ r : Form a ⊤ 1, d a ⊤ 1 r = 0 ∧ Small ν l (fun i => u i - r) := by
  refine glue_closed_limit h.holomorphic.oriented (fun x => ?_)
  obtain ⟨P,Q,H⟩ := ht x
  have hp := fun z hz => (H z hz).1
  have hq := fun z hz => (H z hz).2.1
  have ep := fun z hz => (H z hz).2.2.1
  have eq := fun z hz => (H z hz).2.2.2.1
  have D : PairDatum ν l (a.chart x).source (fun i => a.inChart (u i).val x - (-Q))
      (fun i => a.inChart (v i).val x - P) := by
    refine ⟨(a.chart x).open_source,shifted_sequence hu hdu
      (fun z hz => (hq z hz).neg) (fun z hz => closed_neg (eq z hz)),
      shifted_sequence hv hdv hp ep,?_⟩
    intro K hc hx
    apply (he.neg x _ hc hx).congr
    intro i
    apply setIntegral_congr_fun hc.measurableSet
    intro z hz
    change ‖-(a.inChart t.val x z - a.inChart (v i).val x z +
        a.inChart ((h.spin 1).act (u i)).val x z)‖^2 =
      ‖a.inChart (v i).val x z - P z - twist 1 (a.inChart (u i).val x z - -Q z)‖^2
    rw [h.spin_chart _ (hx hz),(H z (hx hz)).2.2.2.2,map_sub,map_neg]
    congr 2
    abel
  obtain ⟨f,hf,hd,hl⟩ := D.solution
  refine ⟨f-Q,fun z hz => (hf z hz).sub (hq z hz),fun z hz =>
    closed_diff (hf z hz) (hq z hz) (hd z hz).1 (eq z hz),?_⟩
  intro K hc hx
  apply (hl K hc hx).congr
  intro i
  apply setIntegral_congr_fun hc.measurableSet
  intro z _
  change ‖a.inChart (u i).val x z - -Q z - f z‖ ^ 2 =
    ‖a.inChart (u i).val x z - (f z - Q z)‖ ^ 2
  congr 2
  abel

end Structure

end
end ConjectureE.BrauerGeometry.Surface
