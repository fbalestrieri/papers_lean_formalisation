import ConjectureE.BrauerGeometry.SurfaceFrame
import ConjectureE.GeometricCohomology.Jets.Shuffle

/-! # Duality on real one-forms on a Hermitian surface -/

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
local notation "B" => Basis (Fin 4) ℝ (V)
local notation "F" => Basis (Fin 2) ℂ (V)
attribute [local instance] formGroup altGroup altSpace

open Hermitian (swap smul add right_smul)

variable {n : ℕ}

def rotate : (V) →L[ℝ] (V) := J • ContinuousLinearMap.id ℝ _

def twist (n : ℕ) : A n →L[ℝ] A n :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM rotate

theorem twist_apply (u : A n) (x : Fin n → (V)) :
    twist n u x = u (fun i => J • x i) := rfl

theorem twist_two (u : A 2) (x y : V) : twist 2 u ![x,y] = u ![J • x,J • y] := by
  rw [twist_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem twist_one (u : A 1) (x : V) : twist 1 u ![x] = u ![J • x] := by
  rw [twist_apply]
  congr 1
  funext i
  fin_cases i
  rfl

theorem one_neg (u : A 1) (x : V) : u ![-x] = -u ![x] := by
  change u.curryLeft (-x) ![] = -u.curryLeft x ![]
  rw [map_neg]
  rfl

theorem twist_sq (u : A 1) : twist 1 (twist 1 u) = -u := by
  ext v
  obtain ⟨x,rfl⟩ : ∃ x, v = ![x] := ⟨v 0,by funext i; fin_cases i; rfl⟩
  rw [twist_one,twist_one,J_sq,one_neg]
  rfl

def dual (w : A 2) : A 1 →L[ℝ] A 3 :=
  (Alt.wedgeMap (V) 2 1 3 rfl w).comp (-twist 1)

theorem dual_apply (w : A 2) (u : A 1) :
    dual w u = Alt.wedgeAt 3 w (-(twist 1 u)) := rfl

variable (b : F)

def realBasis (b : F) : B :=
  (complexBasis 2).map (b.equivFun.symm.restrictScalars ℝ)

theorem realBasis_eq : ⇑(realBasis b) = realFrame b := (realFrame_eq b).symm

def dot (u v : A 1) : ℝ :=
  ∑ i : Fin 4, u ![realFrame b i] * v ![realFrame b i]

theorem dot_comm (u v : A 1) : dot b u v = dot b v u := by
  unfold dot
  simp only [mul_comm]

theorem dot_pos (u : A 1) (hu : u ≠ 0) : 0 < dot b u u := by
  have he : ∃ i : Fin 4, u ![realFrame b i] ≠ 0 := by
    by_contra! h
    apply hu
    apply onBasis_injective (realBasis b) ℝ
    funext v
    change u (realBasis b ∘ v) = 0
    rw [realBasis_eq,show realFrame b ∘ v = ![realFrame b (v 0)]
      from by funext i; fin_cases i; rfl]
    exact h _
  obtain ⟨i,hi⟩ := he
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

variable (w : A 2)
    (hi : ∀ u v, w ![J • u,J • v] = w ![u,v])
    (h : ∀ i j, w ![b i,b j] = 0)
    (h' : ∀ i j, w ![b i,J • b j] = if i = j then 1 else 0)

include hi h h' in
theorem frame_dual (u v : A 1) :
    Alt.wedgeAt 4 u (dual w v) rfl (realFrame b) = dot b u v := by
  rw [dual_apply,realFrame,Shuffle.wedge13]
  norm_num [Shuffle.wedge21,hi,h,h',turn w hi,twist_one,J_sq,one_neg,
    dot,Fin.sum_univ_succ,realFrame]
  ring

variable (hp : ∀ u, u ≠ 0 → 0 < w ![u,J • u])

include hi hp in
theorem dual_comm (u v : A 1) :
    Alt.wedgeAt 4 u (dual w v) = Alt.wedgeAt 4 v (dual w u) := by
  obtain ⟨b,h,h'⟩ := frame w hi hp
  apply top_ext (realBasis b)
  rw [realBasis_eq,frame_dual b w hi h h',frame_dual b w hi h h',dot_comm]

include hi hp in
theorem dual_pos (u : A 1) (hu : u ≠ 0) :
    0 < Alt.wedgeAt 4 u (dual w u) rfl (complexBasis 2) := by
  obtain ⟨b,h,h'⟩ := frame w hi hp
  have he := frame_dual b w hi h h' u u
  rw [realFrame_eval] at he
  exact pos_of_mul_pos_right (he.symm ▸ dot_pos b u hu) (transform_nonneg b)

end
end ConjectureE.BrauerGeometry.Surface
