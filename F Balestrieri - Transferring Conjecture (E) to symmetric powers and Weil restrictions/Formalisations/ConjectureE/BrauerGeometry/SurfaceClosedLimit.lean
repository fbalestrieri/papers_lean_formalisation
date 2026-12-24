import ConjectureE.BrauerGeometry.SurfaceDecomposition
import ConjectureE.BrauerGeometry.SurfaceProjection
import ConjectureE.BrauerGeometry.SurfaceInterior
import ConjectureE.GeometricCohomology.Jets.ClosedLimit

/-! # Closed limits of the residual in the gradient decomposition -/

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

theorem pure_local {t : Form a ⊤ 1} (ht : LocalPair t) : h.Pure t := by
  rw [h.pure_iff]
  apply Form.ext
  intro x hx
  obtain ⟨P,Q,H⟩ := ht x
  have he : a.inChart t.val x =ᶠ[𝓝 (a.centre x)] P + twist 1 ∘ Q := by
    filter_upwards [(a.chart x).open_source.eventually_mem (a.centre_mem x)] with z hz
    exact (H z hz).2.2.2.2
  obtain ⟨hs,hs',hp,hq,_⟩ := H _ (a.centre_mem x)
  have hd := hs'.differentiableAt (by simp)
  rw [h.spin_apply,d_apply _ hx,he.extDeriv_eq,extDeriv_add
    (hs.differentiableAt (by simp)) ((twist 1).differentiableAt.comp _ hd),
    hp,zero_add,differential_spin hd]
  apply exterior_spin
  change twist 2 (extDeriv Q (a.centre x)) = _
  rw [hq,map_zero]
  exact hq.symm

variable {ι : Type} {l : Filter ι} {u : ι → Form a ⊤ 1}

theorem chart_sequence (hu : LocalCauchy ν l u)
    (hd : Small ν l (fun i => d a ⊤ 1 (u i))) :
    Limits.Sequence ν l (a.chart x).source (fun i => a.inChart (u i).val x) := by
  refine ⟨fun i z hz => Form.smooth (u i) x hz trivial,?_,?_⟩
  · intro K hc hx
    apply (hu x _ hc hx).congr
    intro i
    apply setIntegral_congr_fun hc.measurableSet
    intro z _
    rfl
  intro K hc hx
  apply (hd x _ hc hx).congr
  intro i
  apply setIntegral_congr_fun hc.measurableSet
  intro z hz
  dsimp only
  rw [d_chart (u i) (hx hz) trivial]

variable [T2Space X] [CompactSpace X]

theorem closed_limit [l.NeBot] (hc : LocalCauchy ν l u)
    (hd : Small ν l (fun i => d a ⊤ 1 (u i)))
    (hs : Small ν l (fun i => d a ⊤ 1 ((h.spin 1).act (u i)))) :
    ∃ t : Form a ⊤ 1, d a ⊤ 1 t = 0 ∧ Small ν l (fun i => u i - t) := by
  refine glue_closed_limit h.holomorphic.oriented (fun x => ?_)
  have H : PairDatum ν l (a.chart x).source (fun i => a.inChart (u i).val x)
      (fun i => a.inChart ((h.spin 1).act (u i)).val x) := by
    refine ⟨(a.chart x).open_source,chart_sequence hc hd,
      chart_sequence ((h.spin 1).cauchy hc) hs,?_⟩
    intro K hK hx
    apply (tendsto_const_nhds (x := (0:ℝ))).congr
    intro i
    have hz0 : (∫ _ in K, (0:ℝ) ∂ν) = 0 := by simp
    rw [← hz0]
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    simp [h.spin_chart _ (hx hz)]
  obtain ⟨f,hf,he,hu⟩ := H.solution
  exact ⟨f,hf,fun z hz => (he z hz).1,hu⟩

theorem residual_limit {s : ℕ → Form a ⊤ 1} (hs : ∀ i, h.Pure (s i))
    (hc : LocalCauchy ν atTop s)
    (ht : WeaklyClosed ν atTop (fun i => h.starOperator.act (s i)))
    (hw : WeaklyClosed ν atTop (fun i => wedgeAt 3 w (s i))) :
    ∃ p : Form a ⊤ 1, d a ⊤ 1 p = 0 ∧ Small ν approximation (fun z => s z.2 - p) := by
  haveI : approximation.NeBot := curry_nontrivial _ _
  have hf : Tendsto Prod.snd approximation (atTop : Filter ℕ) := second_factor _ _
  obtain ⟨v,hv,hd,hs'⟩ := h.smooth_estimate hs hc ht hw
  obtain ⟨p,hp,he⟩ := h.closed_limit ((hc.comp hf).perturb hv) hd hs'
  refine ⟨p,hp,?_⟩
  convert he.sub hv using 1
  funext z
  abel

end Structure

end
end ConjectureE.BrauerGeometry.Surface
