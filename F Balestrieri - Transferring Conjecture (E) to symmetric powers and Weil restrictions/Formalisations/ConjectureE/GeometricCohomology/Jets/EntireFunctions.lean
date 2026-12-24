import ConjectureE.GeometricCohomology.Jets.LineGrowth
import ConjectureE.GeometricCohomology.Jets.RootBranch
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! # Separately entire functions of polynomial growth -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter Polynomial
namespace Analytification.Connected

variable {m n d r : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev PolyVec (n : ℕ) := MvPolynomial (Fin n) ℂ

def EntireLines {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ) : Prop :=
  ∀ x v : E, Differentiable ℂ (fun z : ℂ => f (x + z • v))

def insert (a : ℂ) (v : Vec n) : Vec (n+1) := Fin.cons a v

theorem insert_add (a b : ℂ) (x v : Vec n) (z : ℂ) :
    insert a x + z • insert b v = insert (a + z * b) (x + z • v) := by
  funext i
  cases i using Fin.cases <;> simp [insert]

variable {f : Vec (n+1) → ℂ}

theorem Growth.insert (h : Growth d f) (a : ℂ) : Growth d (f ∘ insert a) := by
  apply h.comp (C := max 1 ‖a‖) _ (le_max_left ..)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [Connected.insert,Fin.cons_zero]
    exact (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..))
  | succ i =>
    rw [Connected.insert,Fin.cons_succ]
    exact ((norm_le_pi_norm x i).trans (le_max_right ..)).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left ..))

theorem EntireLines.insert (h : EntireLines f) (a : ℂ) : EntireLines (f ∘ insert a) := by
  intro x v
  simpa only [insert_add,mul_zero,add_zero,Function.comp_apply] using
    h (Connected.insert a x) (Connected.insert 0 v)

theorem interpolate_insert (h : EntireLines f) (hg : Growth d f) (x : Vec n) (a : ℂ) :
    (∑ i ∈ Finset.range (d+1), f (insert (node i) x) * eval a (weight d i)) =
      f (insert a x) := by
  simpa only [insert_add,mul_one,zero_add,smul_zero,add_zero] using
    line_interpolation (h (insert 0 x) (insert 1 0)) (hg.line _ _) a

theorem eval_first (p : ℂ[X]) (x : Vec (n+1)) :
    MvPolynomial.eval x (aeval (MvPolynomial.X 0 : PolyVec (n+1)) p) = eval (x 0) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,eval_add,ha,hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,map_mul,map_pow,
      MvPolynomial.eval_X,eval_mul,eval_C,eval_pow,eval_X]
    rw [show algebraMap ℂ (PolyVec _) = MvPolynomial.C from rfl,MvPolynomial.eval_C]

theorem linewise_polynomial {f : Vec n → ℂ} (h : EntireLines f) (hg : Growth d f) :
    ∃ P : PolyVec n, ∀ x, MvPolynomial.eval x P = f x := by
  induction n with
  | zero =>
    exact ⟨MvPolynomial.C (f 0),fun x => by rw [MvPolynomial.eval_C,Subsingleton.elim x 0]⟩
  | succ n ih =>
    choose P hP using fun i => ih (h.insert (node i)) (hg.insert (node i))
    refine ⟨∑ i ∈ Finset.range (d+1),
      MvPolynomial.rename Fin.succ (P i) *
        aeval (MvPolynomial.X 0 : PolyVec (n+1)) (weight d i),fun x => ?_⟩
    rw [map_sum]
    simp only [map_mul,MvPolynomial.eval_rename,hP,Function.comp_apply,eval_first]
    rw [interpolate_insert h hg]
    exact congrArg f (Fin.cons_self_tail x)

/-- Multiplication by the square of a local equation extends a bounded
holomorphic function by zero. No regularity is assumed along its zero set. -/
theorem clear_zeros {f g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ x, g x ≠ 0 → DifferentiableAt ℂ f x) (hb : Growth d f) :
    Differentiable ℂ (fun z => g z ^ 2 * f z) := by
  intro z
  by_cases hz : g z = 0
  · obtain ⟨M,_,hf⟩ := hb
    have hc : ContinuousAt (fun w : ℂ => g (z+w) * f (z+w)) 0 := by
      rw [ContinuousAt,add_zero,hz,zero_mul,tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (g := fun w => ‖g (z+w)‖ * (M * max 1 ‖z+w‖ ^ d)) ?_ ?_
      · intro w
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
      · have hc : Continuous (fun w => ‖g (z+w)‖ * (M * max 1 ‖z+w‖ ^ d)) := by
          have hg' := hg.continuous
          fun_prop
        simpa [hz] using (hc.continuousAt (x := 0)).tendsto
    have ht := (hasDerivAt_iff_tendsto_slope_zero.mp (hg z).hasDerivAt).mul
      hc.continuousWithinAt.tendsto
    simp only [add_zero,hz,zero_mul,mul_zero,sub_zero,smul_eq_mul] at ht
    apply HasDerivAt.differentiableAt (f' := 0)
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa only [smul_eq_mul,hz,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,sq,mul_assoc]
      using ht
  · exact ((hg z).pow 2).mul (h z hz)

end Analytification.Connected

end
end ConjectureE.GeometricCohomology.Jet
