import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Persistence of simple roots for arbitrary coefficient perturbations -/

open Polynomial Filter Topology
namespace ConjectureE.LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {E : Type} [NontriviallyNormedField E] [CompleteSpace E]

/-- Simultaneous evaluation in the coefficients and the root variable. -/
def evaluate {d : ℕ} (x : (Fin d → E) × E) : E := ∑ i : Fin d, x.1 i * x.2 ^ (i : ℕ)

omit [CompleteSpace E] in
theorem analytic_evaluate {d : ℕ} (x : (Fin d → E) × E) : AnalyticAt E evaluate x := by
  apply Finset.analyticAt_fun_sum
  intro i _
  let f := (ContinuousLinearMap.proj (R := E) (φ := fun _ : Fin d => E) i).comp
    (ContinuousLinearMap.fst E (Fin d → E) E)
  exact (f.analyticAt x).mul (((ContinuousLinearMap.snd E (Fin d → E) E).analyticAt x).pow i.val)

omit [CompleteSpace E] in
theorem evaluate_coeff {d : ℕ} (P : E[X]) (h : P.natDegree < d) (z : E) :
    evaluate (fun i : Fin d => P.coeff i.val,z) = P.eval z := by
  rw [eval_eq_sum_range' h,← Fin.sum_univ_eq_sum_range]
  rfl

/-- A branch of roots tending to the specified simple root. -/
theorem root_branch {d : ℕ} (P : E[X]) (hd : P.natDegree < d) (z : E)
    (hz : P.eval z = 0) (hne : P.derivative.eval z ≠ 0) :
    ∃ a : (Fin d → E) → E, Tendsto a (𝓝 (fun i => P.coeff i.val)) (𝓝 z) ∧
      ∀ᶠ c in 𝓝 (fun i : Fin d => P.coeff i.val), evaluate (c,a c) = 0 := by
  let c : Fin d → E := fun i => P.coeff i.val
  let x := (c,z)
  have he : (fun y => evaluate (c,y)) = fun y => P.eval y := funext (evaluate_coeff P hd)
  have df := (analytic_evaluate x).hasStrictFDerivAt
  have inv : ((fderiv E evaluate x).comp (ContinuousLinearMap.inr E (Fin d → E) E)).IsInvertible := by
    have d := df.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := E) c z)
    change HasFDerivAt (fun y => evaluate (c,y)) _ z at d
    rw [he] at d
    rw [d.unique (((P.hasStrictDerivAt z).hasStrictFDerivAt_equiv hne).hasFDerivAt)]
    exact ContinuousLinearMap.isInvertible_equiv
  have h0 : evaluate x = 0 := (evaluate_coeff P hd z).trans hz
  exact ⟨_,df.tendsto_implicitFunctionOfProdDomain inv,
    (df.eventually_apply_implicitFunctionOfProdDomain inv).mono fun _ h => h.trans h0⟩

end
end ConjectureE.LocalApproximation
