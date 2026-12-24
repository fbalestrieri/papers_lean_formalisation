import ConjectureE.GeometricCohomology.TupleLocality
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Quantitative shrinkage under barycentric subdivision -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Subdivision

open CategoryTheory AlgebraicTopology
open scoped Simplicial

variable {A B K : Type} [AddCommGroup K] {n : ℕ}

variable {b : Centre A} {c : Centre B}

open Metric Filter
open scoped Topology
variable [MetricSpace A] {r : ℝ}

def ratio (n : ℕ) : ℝ := n / ((n : ℝ) + 1)

theorem ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by unfold ratio; positivity

theorem ratio_lt (n : ℕ) : ratio n < 1 := by
  rw [ratio,div_lt_iff₀ (by positivity)]
  linarith

theorem ratio_mono : Monotone ratio := by
  intro i j h
  have he : (i : ℝ) ≤ j := by exact_mod_cast h
  rw [ratio,ratio,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def Diameter (v : Tuple A n) (r : ℝ) : Prop :=
  ∀ i j, dist (v i) (v j) ≤ r

structure Contracts (b : Centre A) : Prop where
  ball : ∀ a r, Closed b (closedBall a r)
  centre : ∀ n (v : Tuple A n) r, 0 ≤ r → Diameter v r →
    ∀ i, dist (v i) (b n v) ≤ ratio n * r

theorem diameter_prepend {v : Tuple A n} {a : A} (hr : 0 ≤ r)
    (hv : Diameter v r) (ha : ∀ i, v i ∈ closedBall a r) :
    Diameter (prepend a v) r := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simpa using hr
  · rename_i j
    rw [dist_comm]
    simpa [prepend] using (mem_closedBall.mp (ha j))
  · rename_i i
    simpa [prepend] using (mem_closedBall.mp (ha i))
  · rename_i i j
    simpa [prepend] using hv i j

/-- Barycentric subdivision reduces the mesh in dimension n by a
factor at most n/(n+1). The auxiliary set tracks all previously
inserted vertices during the induction over the faces. -/
theorem Contracts.shrink (hb : Contracts b) {s : Set A} (hs : Closed b s)
    (u : Form A K n) (hr : 0 ≤ r)
    (hu : ∀ v, (∀ i, v i ∈ s) → Diameter v (ratio n * r) → u v = 0)
    (v : Tuple A n) (hv : ∀ i, v i ∈ s) (hdiam : Diameter v r) :
    sd b K n u v = 0 := by
  induction n generalizing s with
  | zero =>
    apply hu v hv
    intro i j
    rw [show i = j by omega,dist_self]
    exact mul_nonneg (ratio_nonneg _) hr
  | succ n ih =>
    let t := s ∩ closedBall (b (n+1) v) (ratio (n+1) * r)
    have ht : Closed b t := fun m w hw =>
      ⟨hs m w (fun i => (hw i).1),hb.ball _ _ m w (fun i => (hw i).2)⟩
    rw [sd_succ,d_apply]
    apply Finset.sum_eq_zero
    intro i _
    apply smul_eq_zero_of_right
    refine ih ht _ ?_ (face v i) ?_ (fun j k => hdiam _ _)
    · intro w hw hd
      apply hu (prepend (b _ v) w)
      · exact prepend_mem (hs _ v hv) (fun j => (hw j).1)
      · apply diameter_prepend (mul_nonneg (ratio_nonneg _) hr)
        · exact fun j k => (hd j k).trans
            (mul_le_mul_of_nonneg_right (ratio_mono (Nat.le_succ _)) hr)
        · exact fun j => (hw j).2
    · exact fun j => ⟨hv _,hb.centre _ v _ hr hdiam _⟩

theorem Contracts.iterations (hb : Contracts b) (u : Form A K n) (hr : 0 ≤ r)
    (m : ℕ) (hu : ∀ w, Diameter w (ratio n ^ m * r) → u w = 0)
    (v : Tuple A n) (hv : Diameter v r) :
    (sd b K n)^[m] u v = 0 := by
  induction m generalizing r v with
  | zero => exact hu _ (by simpa)
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine hb.shrink (s := Set.univ) (fun _ _ _ => trivial) _ hr ?_ v
      (fun _ => trivial) hv
    intro w _ hw
    apply ih (mul_nonneg (ratio_nonneg _) hr) _ w hw
    intro w' hw'
    apply hu w'
    rw [pow_succ,mul_assoc]
    exact hw'

end Node.Subdivision

end
end ConjectureE.GeometricCohomology
