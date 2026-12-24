import ConjectureE.GeometricCohomology.Jets.UnitaryFrame
import Mathlib.RingTheory.Complex
import ConjectureE.GeometricCohomology.Jets.FormQuadratic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Unitary frames and volume on complex surfaces -/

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

open Hermitian (swap smul add right_smul)

theorem complex_smul (r : ℂ) (v : V) :
    r • v = r.re • v + r.im • (J • v) := by
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Complex.real_smul,smul_eq_mul]
  rw [← mul_assoc,← add_mul,Complex.re_add_im]

theorem J_sq (v : V) : J • J • v = -v := by rw [smul_smul,Complex.I_mul_I,neg_one_smul]

variable (w : Alt (V) 2)
    (hi : ∀ u v, w ![J • u,J • v] = w ![u,v])
    (hp : ∀ u, u ≠ 0 → 0 < w ![u,J • u])

include hi in
theorem turn (u v : V) : w ![J • u,v] = -w ![u,J • v] := by
  have he := hi u (J • v)
  rw [J_sq,← neg_one_smul ℝ v,right_smul,neg_one_mul] at he
  linarith

def pair (u v : V) : ℂ := ⟨w ![u,J • v],w ![u,v]⟩

include hi hp in
@[implicit_reducible] def core : InnerProductSpace.Core ℂ (V) where
  inner := pair w
  conj_inner_symm := by
    intro x y
    apply Complex.ext
    · change w ![y,J • x] = w ![x,J • y]
      rw [swap,turn w hi,neg_neg]
    change -w ![y,x] = w ![x,y]
    exact (swap w x y).symm
  re_inner_nonneg := by
    intro x
    change 0 ≤ w ![x,J • x]
    by_cases h : x = 0
    · rw [h,smul_zero]
      exact le_of_eq (w.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)).symm
    exact (hp x h).le
  add_left := by
    intro x y z
    apply Complex.ext <;> exact add w _ _ _
  smul_left := by
    intro x y r
    rw [complex_smul]
    apply Complex.ext
    · change w ![_,J • y] = (conj r * pair w x y).re
      rw [add,smul,smul,hi,Complex.mul_re,Complex.conj_re,Complex.conj_im]
      simp only [pair]
      ring
    change w ![_,y] = (conj r * pair w x y).im
    rw [add,smul,smul,turn w hi,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    simp only [pair]
    ring
  definite := by
    intro x hx
    by_contra hn
    exact (hp x hn).ne' (congrArg Complex.re hx)

include hi hp in
theorem frame : ∃ b : Basis (Fin 2) ℂ (V),
    (∀ i j, w ![b i,b j] = 0) ∧ (∀ i j, w ![b i,J • b j] = if i = j then 1 else 0) := by
  obtain ⟨b,hb⟩ := core_basis (core w hi hp) (n := 2) (by simp)
  have he (i j) : pair w (b i) (b j) = if i = j then 1 else 0 := hb i j
  refine ⟨b,fun i j => ?_,fun i j => ?_⟩
  · have hh := congrArg Complex.im (he i j)
    simpa [pair,apply_ite Complex.im] using hh
  have hh := congrArg Complex.re (he i j)
  simpa [pair,apply_ite Complex.re] using hh

def realFrame (b : Basis (Fin 2) ℂ (V)) : Fin 4 → (V) :=
  ![b 0,J • b 0,b 1,J • b 1]

abbrev transform (b : Basis (Fin 2) ℂ (V)) : (V) →L[ℝ] (V) :=
  (b.equivFun.symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap

theorem realFrame_eq (b : Basis (Fin 2) ℂ (V)) :
    realFrame b = transform b ∘ complexBasis 2 := by
  rw [complexBasis_two]
  funext i
  fin_cases i <;> simp [realFrame]

theorem realFrame_eval (b : Basis (Fin 2) ℂ (V)) (u : Alt (V) 4) :
    u (realFrame b) = (transform b).det * u (complexBasis 2) := by
  rw [realFrame_eq]
  exact coefficient_det (complexBasis 2) (transform b) u

theorem transform_nonneg (b : Basis (Fin 2) ℂ (V)) : 0 ≤ (transform b).det := by
  change 0 ≤ LinearMap.det (b.equivFun.symm.toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
  exact Complex.normSq_nonneg _

end
end ConjectureE.BrauerGeometry.Surface
