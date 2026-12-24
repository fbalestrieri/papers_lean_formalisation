import ConjectureE.BrauerGeometry.SurfaceProjected

/-! # Rotation preserves one-forms with exterior derivative of type (1,1) -/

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

open Topology Filter Multiplier

theorem exterior_value (L : (V) →L[ℝ] A 1) (u v : V) :
    exterior (V) 1 L ![u,v] = L u ![v] - L v ![u] := by
  change ContinuousAlternatingMap.alternatizeUncurryFin L ![u,v] = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  simp [sub_eq_add_neg,show (0 : Fin 2).removeNth ![u,v] = ![v] from
    by funext i; fin_cases i; rfl,show (1 : Fin 2).removeNth ![u,v] = ![u] from
    by funext i; fin_cases i; rfl]

theorem exterior_spin (L : (V) →L[ℝ] A 1)
    (ht : twist 2 (exterior (V) 1 L) = exterior (V) 1 L) :
    twist 2 (exterior (V) 1 ((twist 1).comp L)) = exterior (V) 1 ((twist 1).comp L) := by
  ext t
  obtain ⟨u,v,rfl⟩ : ∃ u v, t = ![u,v] := ⟨t 0,t 1,by funext i; fin_cases i <;> rfl⟩
  have he := congrArg (fun q : A 2 => q ![J • u,v]) ht
  dsimp only at he
  rw [twist_two,J_sq,neg_left,exterior_value,exterior_value] at he
  rw [twist_two,exterior_value,exterior_value]
  simp only [ContinuousLinearMap.comp_apply,twist_one,J_sq,one_neg]
  linarith

theorem differential_spin {f : (V) → A 1} (hf : DifferentiableAt ℝ f z) :
    extDeriv (twist 1 ∘ f) z = exterior (V) 1 ((twist 1).comp (fderiv ℝ f z)) := by
  change exterior (V) 1 (fderiv ℝ (twist 1 ∘ f) z) = _
  rw [((twist 1).hasFDerivAt.comp z hf.hasFDerivAt).fderiv]

namespace Structure

def Pure (u : Form a ⊤ 1) : Prop := h.defect.act (d a ⊤ 1 u) = 0

theorem pure_iff (u : Form a ⊤ 1) : h.Pure u ↔ (h.spin 2).act (d a ⊤ 1 u) = d a ⊤ 1 u :=
  sub_eq_zero

theorem pure_of_closed (u : Form a ⊤ 1) (hu : d a ⊤ 1 u = 0) : h.Pure u := by
  rw [Pure,hu,map_zero]

theorem pure_add {u v : Form a ⊤ 1} (hu : h.Pure u) (hv : h.Pure v) : h.Pure (u+v) := by
  rw [Pure,map_add,map_add,hu,hv,add_zero]

theorem pure_spin {u : Form a ⊤ 1} (hu : h.Pure u) : h.Pure ((h.spin 1).act u) := by
  rw [h.pure_iff] at hu ⊢
  apply Form.ext
  intro x hx
  have he := congrArg (fun q : Form a ⊤ 2 => q.val x) hu
  dsimp only at he
  rw [h.spin_apply,d_apply _ hx] at he
  have hg : a.inChart ((h.spin 1).act u).val x =ᶠ[𝓝 (a.centre x)]
      twist 1 ∘ (a.inChart u.val x) := by
    filter_upwards [(a.chart x).open_source.eventually_mem (a.centre_mem x)] with z hz
    exact h.spin_chart u hz
  rw [h.spin_apply,d_apply _ hx,hg.extDeriv_eq,
    differential_spin ((Form.smoothAt u hx).differentiableAt (by simp))]
  exact exterior_spin _ he

theorem pure_gradient (u : Form a ⊤ 0) : h.Pure (d a ⊤ 0 u) := h.pure_of_closed _ (d_d u)

theorem pure_pair (f g : Form a ⊤ 0) :
    h.Pure (d a ⊤ 0 f + (h.spin 1).act (d a ⊤ 0 g)) :=
  h.pure_add (h.pure_gradient f) (h.pure_spin (h.pure_gradient g))

end Structure

end
end ConjectureE.BrauerGeometry.Surface
