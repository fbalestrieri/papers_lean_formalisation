import ConjectureE.BrauerGeometry.SurfaceEnergy
import ConjectureE.GeometricCohomology.Jets.HarmonicSequence
import ConjectureE.GeometricCohomology.Jets.CauchyTransfer

/-! # Projection away from real and imaginary gradients -/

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
local notation "β" => complexBasis 2
local notation "ν" => Module.Basis.addHaar (complexBasis 2)

variable [CompactSpace X] [T2Space X]

def variations : Submodule ℝ (Form a ⊤ 1) :=
  LinearMap.range (d a ⊤ 0) ⊔ LinearMap.range ((h.spin 1).act.comp (d a ⊤ 0))

omit [T2Space X] [CompactSpace X] in
theorem mem_variations (u : Form a ⊤ 1) :
    u ∈ h.variations ↔ ∃ f g, h.pair f g = u := by
  rw [variations,Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨f,rfl⟩,_,⟨g,rfl⟩,rfl⟩
    exact ⟨f,g,rfl⟩
  rintro ⟨f,g,rfl⟩
  exact ⟨_,⟨f,rfl⟩,_,⟨g,rfl⟩,rfl⟩

theorem minimizing (u : Form a ⊤ 1) :
    ∃ (s : ℕ → Form a ⊤ 1) (f g : ℕ → Form a ⊤ 0),
      (∀ i, s i = u + h.pair (f i) (g i)) ∧ LocalCauchy ν atTop s ∧
      LocalCauchy ν atTop (fun i => d a ⊤ 0 (f i)) ∧
      LocalCauchy ν atTop (fun i => d a ⊤ 0 (g i)) ∧
      WeaklyClosed ν atTop (fun i => h.starOperator.act (s i)) ∧
      WeaklyClosed ν atTop (fun i => wedgeAt 3 w (s i)) := by
  obtain ⟨s,c,hs,_,hc,hv⟩ := projection h.energy h.energy_symm h.energy_nonneg h.variations u
  choose f g hfg using fun i => (h.mem_variations _).mp (hs i)
  have he (i : ℕ) : s i = u + h.pair (f i) (g i) := by rw [hfg]; abel
  have hh (i j : ℕ) : s i - s j = h.pair (f i - f j) (g i - g j) := by
    rw [he i,he j,add_sub_add_left_eq_sub,h.pair_sub]
  have hfg' := hc
  simp_rw [hh] at hfg'
  obtain ⟨hf,hg⟩ := h.pair_cauchy hfg'
  refine ⟨s,f,g,he,h.star_positive.small h.holomorphic.oriented hc,hf,hg,?_,?_⟩
  · apply weak_from_exact h.holomorphic.oriented β (m := 0) (k := 3) rfl
    intro t
    exact hv _ (Submodule.mem_sup_left ⟨t,rfl⟩)
  apply weak_from_exact h.holomorphic.oriented β (m := 0) (k := 3) rfl
  intro t
  have hh' := (hv ((h.spin 1).act (d a ⊤ 0 t)) (Submodule.mem_sup_right ⟨t,rfl⟩)).neg
  simp only [h.energy_spin,neg_neg,neg_zero,h.energy_apply,h.star_spin] at hh'
  exact hh'

theorem smooth_estimate {s : ℕ → Form a ⊤ 1}
    (hs : ∀ i, h.Pure (s i)) (hc : LocalCauchy ν atTop s)
    (ht : WeaklyClosed ν atTop (fun i => h.starOperator.act (s i)))
    (hw : WeaklyClosed ν atTop (fun i => wedgeAt 3 w (s i))) :
    ∃ v : ℝ × ℕ → Form a ⊤ 1, Small ν approximation (fun z => v z - s z.2) ∧
      Small ν approximation (fun z => d a ⊤ 1 (v z)) ∧
      Small ν approximation (fun z => d a ⊤ 1 ((h.spin 1).act (v z))) := by
  obtain ⟨b,hb⟩ := chart_partition a
  let v := GeometricCohomology.Jet.Smoothing.smooth ν b s
  refine ⟨v,smooth_close h.holomorphic.oriented hb hc,?_,?_⟩
  · have hh := smooth_d h.holomorphic.oriented (leftWedge w (n := 1) rfl) hb hc hw
    apply h.small_d
    · change Small ν approximation (fun z => d a ⊤ 3 (wedgeAt 3 w (v z))) at hh
      simp_rw [h.d_omega] at hh
      exact hh
    exact h.smooth_projected (Multiplier.one a 1) hb hc hs
  have hh := smooth_d h.holomorphic.oriented h.starOperator hb hc ht
  apply h.small_d
  · change Small ν approximation (fun z => d a ⊤ 3 (h.starOperator.act (v z))) at hh
    have H (z : ℝ × ℕ) : d a ⊤ 3 (h.starOperator.act (v z)) =
        -(wedgeAt 4 w (d a ⊤ 1 ((h.spin 1).act (v z)))) := by
      rw [h.star_apply,h.d_omega,map_neg]
      exact (wedgeLinear 4 a ⊤ 2 2 rfl w).map_neg _
    simp_rw [H] at hh
    simpa only [neg_neg] using hh.neg
  exact h.smooth_projected (h.spin 1) hb hc (fun i => h.pure_spin (hs i))

end Structure

end
end ConjectureE.BrauerGeometry.Surface
