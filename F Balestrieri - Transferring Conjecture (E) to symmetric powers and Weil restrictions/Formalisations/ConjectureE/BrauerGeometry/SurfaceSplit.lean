import ConjectureE.BrauerGeometry.SurfaceShift
import ConjectureE.GeometricCohomology.DeRham.Theorem

/-! # Splitting local pairs on compact Kähler surfaces with vanishing first Betti number -/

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

theorem cauchy_neg (hu : LocalCauchy ν l u) : LocalCauchy ν l (fun i => -u i) := by
  unfold LocalCauchy at hu ⊢
  convert hu.neg using 1
  funext z
  change -u z.1 - -u z.2 = -(u z.1 - u z.2)
  simp only [sub_eq_add_neg,neg_add,neg_neg]

theorem small_constant [l.NeBot] (he : Small ν l (fun _ => p)) : p = 0 := by
  have hh : Small ν l (fun _ => p - 0) := by simpa only [sub_zero] using he
  apply Subtype.ext
  funext x
  have hl : InChartLimit ν l (fun _ => p) x (a.inChart p.val x) := by
    intro K hc hx
    simp
  have hg := limit_eq hh hl (fun z hz => Form.smooth p x hz trivial) _ (a.centre_mem x)
  rw [a.inChart_centre,a.inChart_centre] at hg
  exact hg.symm

variable [T2Space X] [CompactSpace X]
open GeometricCohomology.Node.Cohomology

theorem split_closed [l.NeBot] (ht : LocalPair t)
    (hu : LocalCauchy ν l u) (hv : LocalCauchy ν l v)
    (hdu : ∀ i, d a ⊤ 1 (u i) = 0) (hdv : ∀ i, d a ⊤ 1 (v i) = 0)
    (he : Small ν l (fun i => t + u i + (h.spin 1).act (v i))) :
    ∃ r s : Form a ⊤ 1, d a ⊤ 1 r = 0 ∧ d a ⊤ 1 s = 0 ∧ t + r + (h.spin 1).act s = 0 := by
  have hh : Small ν l (fun i => (h.spin 1).act t - v i + (h.spin 1).act (u i)) := by
    convert (h.spin 1).small he using 1
    funext i
    rw [map_add,map_add,h.spin_sq]
    abel
  obtain ⟨r,hr,hr'⟩ := h.shifted_limit (h.local_spin ht) hu hv hdu hdv hh
  have hv' : Small ν l (fun i => t - -u i + (h.spin 1).act (v i)) := by
    simpa only [sub_neg_eq_add] using he
  obtain ⟨s,hs,hs'⟩ := h.shifted_limit ht hv (cauchy_neg hu) hdv
    (fun i => by rw [map_neg,hdu,neg_zero]) hv'
  refine ⟨r,s,hr,hs,small_constant (l := l) ?_⟩
  convert (he.sub hr').sub ((h.spin 1).small hs') using 1
  funext i
  rw [map_sub]
  abel

theorem primitive_exists (hf : Subsingleton (Singular X ℝ 1)) (hp : d a ⊤ 1 p = 0) :
    ∃ f : Form a ⊤ 0, d a ⊤ 0 f = p :=
  (class_zero (a := a) (n := 0) ⟨p,hp⟩).mp (hf.elim _ _)

theorem split_pair (hf : Subsingleton (Singular X ℝ 1)) (ht : LocalPair t) :
    ∃ f g : Form a ⊤ 0, t = h.pair f g := by
  haveI : approximation.NeBot := curry_nontrivial _ _
  have hlim : Tendsto Prod.snd approximation (atTop : Filter ℕ) := second_factor _ _
  obtain ⟨s,f,g,hs,hc,h₁,h₂,ha,hb⟩ := h.minimizing t
  have hp (i : ℕ) : h.Pure (s i) := by
    rw [hs i]
    exact h.pure_add (h.pure_local ht) (h.pure_pair _ _)
  obtain ⟨q,hq,hq'⟩ := h.residual_limit hp hc ha hb
  let u := fun z : ℝ × ℕ => d a ⊤ 0 (f z.2)
  let v := fun z : ℝ × ℕ => d a ⊤ 0 (g z.2)
  have he : Small ν approximation (fun z => t - q + u z + (h.spin 1).act (v z)) := by
    convert hq' using 1
    funext z
    rw [hs]
    unfold pair u v
    abel
  obtain ⟨r,p,hr,hp,H⟩ := h.split_closed (local_diff ht hq) (h₁.comp hlim) (h₂.comp hlim)
    (fun _ => d_d _) (fun _ => d_d _) he
  obtain ⟨F,hF⟩ := primitive_exists hf (p := q-r) (by rw [map_sub,hq,hr,sub_self])
  obtain ⟨G,hG⟩ := primitive_exists hf (p := -p) (by rw [map_neg,hp,neg_zero])
  refine ⟨F,G,?_⟩
  rw [pair,hF,hG,map_neg]
  exact sub_eq_zero.mp (by convert H using 1; abel)

end Structure

/-- Smooth real one-forms locally split into closed parts and their
rotations are sums of a global differential and a rotated differential. -/
theorem decompose : Decomposition := by
  intro X _ _ a w h hf t ht
  exact h.split_pair hf ht

end
end ConjectureE.BrauerGeometry.Surface
