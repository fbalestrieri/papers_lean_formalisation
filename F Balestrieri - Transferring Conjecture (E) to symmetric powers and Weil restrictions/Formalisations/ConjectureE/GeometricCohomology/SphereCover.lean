import ConjectureE.GeometricCohomology.SubspaceCover
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Contractible

/-! # Two nested open covers in punctured real three-space -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Excision

open CategoryTheory AlgebraicTopology

open scoped Simplicial
open Cohomology Subdivision

namespace Sphere
variable {K : Type} [CommRing K]

abbrev E := EuclideanSpace ℝ (Fin 3)

def half (W : Set E) (i : Fin 3) (e : ℝ) : Set E :=
  {v | v ∈ W ∨ 0 < e * v i}

def wider (W : Set E) (i : Fin 3) : Set E :=
  {v | v ∈ W ∨ v i ≠ 0}

theorem coord_continuous (i : Fin 3) : Continuous (fun v : E => v i) :=
  (EuclideanSpace.proj i).continuous

theorem half_open {W : Set E} (h : IsOpen W) (i : Fin 3) (e : ℝ) :
    IsOpen (half W i e) :=
  h.union (isOpen_lt continuous_const (continuous_const.mul (coord_continuous i)))

theorem half_cover {W : Set E} (h : IsOpen W) (i : Fin 3) :
    Cover (wider W i) (half W i 1) (half W i (-1)) W where
  left := half_open h _ _
  right := half_open h _ _
  union x := by
    simp only [wider,half,Set.mem_setOf,one_mul,neg_one_mul]
    by_cases hx : x ∈ W
    · simp [hx]
    · simp only [hx,false_or]
      constructor <;> intro he
      · rcases lt_or_gt_of_ne he with h'|h'
        · exact .inr (by linarith)
        · exact .inl h'
      · rcases he with h'|h' <;> linarith
  inter x := by
    simp only [half,Set.mem_setOf,one_mul,neg_one_mul]
    constructor
    · exact fun h => ⟨.inl h,.inl h⟩
    · rintro ⟨h|h,h'|h'⟩ <;> first | assumption | linarith

def axis (i : Fin 3) (e : ℝ) : E := EuclideanSpace.single i e

theorem axis_same (i : Fin 3) (e : ℝ) : axis i e i = e := by
  simp [axis]

theorem half_contractible {W : Set E} {i : Fin 3} {e : ℝ}
    (he : e ≠ 0)
    (hw : ∀ v ∈ W, ∀ a b : ℝ, 0 < b → a • axis i e + b • v ∈ W) :
    ContractibleSpace (half W i e) := by
  have ha : axis i e ∈ half W i e :=
    .inr (by rw [axis_same]; exact mul_self_pos.mpr he)
  apply StarConvex.contractibleSpace (x := axis i e) _ ⟨_,ha⟩
  intro v hv a b h₁ h₂ hab
  rcases h₂.eq_or_lt with h|h
  · subst b
    rw [add_zero] at hab
    simpa [hab] using ha
  rcases hv with hv|hv
  · exact .inl (hw v hv a b h)
  · right
    change 0 < e * (a * axis i e i + b * v i)
    rw [axis_same,mul_add,mul_left_comm e a,mul_left_comm e b]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h₁ (mul_self_nonneg _)) (mul_pos h hv)

def first : Set E := {v | v 0 ≠ 0}

abbrev axial : Set E := wider first 1

abbrev punctured : Set E := wider axial 2

theorem first_open : IsOpen first :=
  isOpen_ne_fun (coord_continuous 0) continuous_const

theorem axial_open : IsOpen axial :=
  first_open.union (isOpen_ne_fun (coord_continuous 1) continuous_const)

theorem punctured_iff (v : E) : v ∈ punctured ↔ v ≠ 0 := by
  change ((v 0 ≠ 0 ∨ v 1 ≠ 0) ∨ v 2 ≠ 0) ↔ _
  constructor
  · rintro h rfl
    simp at h
  · intro hn
    by_contra! h
    apply hn
    ext i
    fin_cases i <;> simp [h]

end Sphere

end Node.Excision

end
end ConjectureE.GeometricCohomology
