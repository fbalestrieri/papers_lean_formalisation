import ConjectureE.GeometricCohomology.Restriction.RectSplit

/-! # Coordinate boxes in complex affine space -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Cartan
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter Metric Complex
variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s t u : Set M} {x : M} {n m : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℂ

structure Axis (n : ℕ) where
  i : Fin n
  turn : Bool
  deriving Fintype

namespace Axis
variable (a : Axis n)

def get (x : Vec n) : ℂ := if a.turn then I * x a.i else x a.i

def put (x : Vec n) (w : ℂ) : Vec n :=
  Function.update x a.i (if a.turn then -I * w else w)

def other : Axis n := ⟨a.i,!a.turn⟩

theorem put_get (x : Vec n) : a.put x (a.get x) = x := by
  rcases a with ⟨j,b⟩
  cases b <;> simp [get,put,← mul_assoc]

theorem get_put (x : Vec n) (w : ℂ) : a.get (a.put x w) = w := by
  rcases a with ⟨j,b⟩
  cases b <;> simp [get,put,← mul_assoc]

theorem get_put_of_ne {a b : Axis n} (h : b.i ≠ a.i) (x : Vec n) (w : ℂ) :
    b.get (a.put x w) = b.get x := by
  simp [get,put,Function.update_of_ne h]

theorem cont : Continuous a.get := by
  unfold get
  split <;> fun_prop

theorem cont_put : Continuous (Function.uncurry a.put) := by
  apply continuous_pi
  intro i
  by_cases h : i = a.i
  · subst i
    simp [Function.uncurry,put]
    split <;> fun_prop
  · simp [Function.uncurry,put,Function.update_of_ne h]
    fun_prop

theorem hol_get (x : Vec n) : HolAt (eucl (Vec n)) a.get x := by
  let L : Vec n →L[ℂ] ℂ := ContinuousLinearMap.proj a.i
  have h : HolAt (eucl (Vec n)) (fun y => y a.i) x := mapAt_analytic (L.analyticAt _)
  unfold get
  split
  · exact (holAt_const I).mul h
  exact h

theorem put_horizontal (x : Vec n) (w : ℂ) :
    MapAt (eucl (Vec n)) (eucl (Vec n)) (fun y => a.put y w) x := by
  apply mapAt_analytic
  apply AnalyticAt.pi
  intro i
  by_cases h : i = a.i
  · subst i
    simp only [put,Function.update_self]
    exact analyticAt_const
  simp only [put,Function.update_of_ne h]
  exact (ContinuousLinearMap.proj i : Vec n →L[ℂ] ℂ).analyticAt _

theorem put_vertical (x : Vec n) (w : ℂ) :
    MapAt (eucl ℂ) (eucl (Vec n)) (a.put x) w := by
  apply mapAt_analytic
  apply AnalyticAt.pi
  intro i
  by_cases h : i = a.i
  · subst i
    simp only [put,Function.update_self]
    split
    · exact analyticAt_const.mul analyticAt_id
    exact analyticAt_id
  simp only [put,Function.update_of_ne h]
  exact analyticAt_const

theorem separate {x y : Vec n} (h : x ≠ y) :
    ∃ a : Axis n, (a.get x).re ≠ (a.get y).re := by
  by_contra! h'
  apply h
  funext i
  exact Complex.ext (h' ⟨i,false⟩) (by simpa [get] using h' ⟨i,true⟩)

theorem other_eq (x : Vec n) :
    (a.other.get x).re = if a.turn then (a.get x).im else -(a.get x).im := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [get,other]

theorem eq_or_other {a b : Axis n} (h : b.i = a.i) :
    b = a ∨ b = a.other := by
  rcases a with ⟨i,c⟩
  rcases b with ⟨j,d⟩
  change j = i at h
  subst j
  cases c <;> cases d <;> simp [other]

end Axis

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
