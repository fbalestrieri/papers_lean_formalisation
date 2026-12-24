import ConjectureE.BrauerGeometry.SurfacePure

/-! # Orthogonality of gradients and rotated gradients -/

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

include h in
theorem d_omega (u : Form a ⊤ 1) :
    d a ⊤ 3 (wedgeAt 3 w u) = wedgeAt 4 w (d a ⊤ 1 u) := by
  rw [d_wedge _ _ (k := 3),h.closed,wedge_zero_left _ (n := 3) (k := 4) rfl,zero_add,
    neg_one_sq,one_smul]

theorem star_spin (u : Form a ⊤ 1) :
    h.starOperator.act ((h.spin 1).act u) = wedgeAt 3 w u := by
  rw [h.star_apply,h.spin_sq,neg_neg]

variable [T2Space X] [CompactSpace X]

def energy : Form a ⊤ 1 →ₗ[ℝ] Form a ⊤ 1 →ₗ[ℝ] ℝ :=
  metric h.holomorphic.oriented h.starOperator β rfl

theorem energy_apply (u v : Form a ⊤ 1) : h.energy u v =
    DeRham.integral h.holomorphic.oriented β (wedgeAt 4 u (h.starOperator.act v)) := rfl

theorem energy_symm (u v : Form a ⊤ 1) : h.energy u v = h.energy v u :=
  h.star_positive.symm h.holomorphic.oriented u v

theorem energy_nonneg (u : Form a ⊤ 1) : 0 ≤ h.energy u u :=
  h.star_positive.metric_nonneg h.holomorphic.oriented u

theorem energy_spin (u v : Form a ⊤ 1) :
    h.energy ((h.spin 1).act u) v = -h.energy u ((h.spin 1).act v) := by
  rw [h.energy_symm,h.energy_apply,h.star_spin,h.energy_apply,h.star_spin,← map_neg]
  congr 1
  rw [wedge_comm v _ (k := 4),wedge_comm w u (k := 3),neg_one_sq,one_smul,
    wedge_assoc u w v (p := 3) (q := 3) (l := 4)]
  norm_num

theorem spin_isometry (u v : Form a ⊤ 1) :
    h.energy ((h.spin 1).act u) ((h.spin 1).act v) = h.energy u v := by
  rw [h.energy_spin,h.spin_sq,map_neg,neg_neg]

theorem energy_orthogonal (f g : Form a ⊤ 0) :
    h.energy (d a ⊤ 0 f) ((h.spin 1).act (d a ⊤ 0 g)) = 0 := by
  rw [h.energy_apply,h.star_spin]
  have he := stokes h.holomorphic.oriented β (wedgeAt 3 f (wedgeAt 3 w (d a ⊤ 0 g)))
  rw [d_wedge f _ (k := 3),h.d_omega,d_d,wedge_zero_right _ (m := 2) (k := 4) rfl,
    wedge_zero_right _ (m := 4) (k := 4) rfl,smul_zero,add_zero] at he
  exact he

def pair (f g : Form a ⊤ 0) : Form a ⊤ 1 := d a ⊤ 0 f + (h.spin 1).act (d a ⊤ 0 g)

theorem energy_pair (f g : Form a ⊤ 0) :
    h.energy (h.pair f g) (h.pair f g) =
      h.energy (d a ⊤ 0 f) (d a ⊤ 0 f) + h.energy (d a ⊤ 0 g) (d a ⊤ 0 g) := by
  simp only [pair,map_add,LinearMap.add_apply,h.spin_isometry,h.energy_orthogonal]
  rw [h.energy_spin,h.energy_orthogonal]
  simp only [neg_zero,zero_add,add_zero]

omit [T2Space X] [CompactSpace X] in
theorem pair_sub (f g f' g' : Form a ⊤ 0) :
    h.pair f g - h.pair f' g' = h.pair (f - f') (g - g') := by
  simp only [pair,map_sub]
  abel

theorem small_energy {ι : Type} {l : Filter ι} {u : ι → Form a ⊤ 1}
    (hu : Tendsto (fun i => h.energy (u i) (u i)) l (𝓝 0)) :
    Small ν l u := h.star_positive.small h.holomorphic.oriented hu

theorem small_pair {ι : Type} {l : Filter ι} {u v : ι → Form a ⊤ 1}
    (hu : Tendsto (fun i => h.energy (u i) (u i) + h.energy (v i) (v i)) l (𝓝 0)) :
    Small ν l u ∧ Small ν l v := by
  constructor
  · exact h.small_energy (squeeze_zero (fun i => h.energy_nonneg (u i))
      (fun i => le_add_of_nonneg_right (h.energy_nonneg (v i))) hu)
  exact h.small_energy (squeeze_zero (fun i => h.energy_nonneg (v i))
    (fun i => le_add_of_nonneg_left (h.energy_nonneg (u i))) hu)

theorem pair_cauchy {ι : Type} {l : Filter ι} {f g : ι → Form a ⊤ 0}
    (hu : Tendsto (fun z : ι × ι =>
      h.energy (h.pair (f z.1 - f z.2) (g z.1 - g z.2))
        (h.pair (f z.1 - f z.2) (g z.1 - g z.2))) (l.curry l) (𝓝 0)) :
    LocalCauchy ν l (fun i => d a ⊤ 0 (f i)) ∧ LocalCauchy ν l (fun i => d a ⊤ 0 (g i)) := by
  simp only [h.energy_pair] at hu
  have he := h.small_pair (u := fun z : ι × ι => d a ⊤ 0 (f z.1 - f z.2))
    (v := fun z : ι × ι => d a ⊤ 0 (g z.1 - g z.2)) hu
  simp only [map_sub] at he
  exact he

end Structure

end
end ConjectureE.BrauerGeometry.Surface
