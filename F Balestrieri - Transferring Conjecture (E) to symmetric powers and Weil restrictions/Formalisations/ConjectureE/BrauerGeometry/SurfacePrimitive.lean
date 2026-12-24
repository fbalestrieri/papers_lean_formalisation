import ConjectureE.BrauerGeometry.SurfaceDual

/-! # The intersection form on real primitive (1,1)-forms on a surface -/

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
local notation "F" => Basis (Fin 2) ℂ (V)
attribute [local instance] formGroup altGroup altSpace

open Hermitian (swap smul add right_smul)

variable (b : F)

def dotTwo (u v : A 2) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
    u ![realFrame b i,realFrame b j] * v ![realFrame b i,realFrame b j] else 0

theorem frame_coordinate (u : A 2) (hu : u ≠ 0) : ∃ i j : Fin 4,
    i < j ∧ u ![realFrame b i,realFrame b j] ≠ 0 := by
  by_contra! h
  have he (i j : Fin 4) : u ![realFrame b i,realFrame b j] = 0 := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact h i j hij
    · exact u.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    rw [swap,h j i hij,neg_zero]
  apply hu
  apply onBasis_injective (realBasis b) ℝ
  funext v
  change u (realBasis b ∘ v) = 0
  rw [realBasis_eq,show realFrame b ∘ v = ![realFrame b (v 0),realFrame b (v 1)]
    from by funext i; fin_cases i <;> rfl]
  exact he _ _

theorem dotTwo_pos (u : A 2) (hu : u ≠ 0) : 0 < dotTwo b u u := by
  obtain ⟨i,j,hij,h⟩ := frame_coordinate b u hu
  unfold dotTwo
  refine Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ =>
    ite_nonneg (mul_self_nonneg _) le_rfl) ⟨i,Finset.mem_univ _,?_⟩
  refine Finset.sum_pos' (fun k _ => ite_nonneg (mul_self_nonneg _) le_rfl)
    ⟨j,Finset.mem_univ _,?_⟩
  rw [if_pos hij]
  exact mul_self_pos.mpr h

theorem dotTwo_expansion (u v : A 2) : dotTwo b u v =
    u ![b 0,J • b 0] * v ![b 0,J • b 0] +
    u ![b 0,b 1] * v ![b 0,b 1] +
    u ![b 0,J • b 1] * v ![b 0,J • b 1] +
    u ![J • b 0,b 1] * v ![J • b 0,b 1] +
    u ![J • b 0,J • b 1] * v ![J • b 0,J • b 1] +
    u ![b 1,J • b 1] * v ![b 1,J • b 1] := by
  simp [dotTwo,Fin.sum_univ_succ,realFrame]
  ring

theorem neg_left (u : A 2) (x y : V) : u ![-x,y] = -u ![x,y] := by
  rw [← neg_one_smul ℝ x,smul,neg_one_mul]

variable (w : A 2)
    (hi : ∀ u v, w ![J • u,J • v] = w ![u,v])
    (h : ∀ i j, w ![b i,b j] = 0)
    (h' : ∀ i j, w ![b i,J • b j] = if i = j then 1 else 0)

include hi h h' in
theorem frame_primitive (u : A 2) (hu : Alt.wedgeAt 4 w u = 0) :
    u ![b 0,J • b 0] + u ![b 1,J • b 1] = 0 := by
  have he := congrArg (fun v : A 4 => v (realFrame b)) hu
  change Alt.wedgeAt 4 w u rfl ![b 0,J • b 0,b 1,J • b 1] = 0 at he
  norm_num [Shuffle.wedge22,hi,h,h',turn w hi] at he
  linarith

include hi h h' in
theorem frame_negative (u : A 2) (hu : Alt.wedgeAt 4 w u = 0)
    (ht : twist 2 u = u) :
    -(Alt.wedgeAt 4 u u rfl (realFrame b)) = dotTwo b u u := by
  have ha := frame_primitive b w hi h h' u hu
  have he (x y : V) : u ![J • x,J • y] = u ![x,y] := by rw [← twist_two,ht]
  rw [realFrame,Shuffle.wedge22,dotTwo_expansion]
  rw [show u ![b 1,J • b 1] = -u ![b 0,J • b 0] by linarith,he,turn u he]
  ring

def cost (w u : A 2) := ‖Alt.wedgeAt 4 w u‖^2 + ‖twist 2 u - u‖^2
def negative (u : A 2) := -(Alt.wedgeAt 4 u u rfl (complexBasis 2))

include hi in
theorem primitive_negative (hp : ∀ u, u ≠ 0 → 0 < w ![u,J • u])
    (u : A 2) (hu : u ≠ 0) (hc : cost w u = 0) : 0 < negative u := by
  obtain ⟨b,h,h'⟩ := frame w hi hp
  have he : Alt.wedgeAt 4 w u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by unfold cost at hc; nlinarith [sq_nonneg ‖twist 2 u - u‖]))
  have hf : twist 2 u = u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by unfold cost at hc; nlinarith [sq_nonneg ‖Alt.wedgeAt 4 w u‖])))
  have hh := frame_negative b w hi h h' u he hf
  rw [realFrame_eval,← mul_neg] at hh
  exact pos_of_mul_pos_right (hh.symm ▸ dotTwo_pos b u hu) (transform_nonneg b)

end
end ConjectureE.BrauerGeometry.Surface
