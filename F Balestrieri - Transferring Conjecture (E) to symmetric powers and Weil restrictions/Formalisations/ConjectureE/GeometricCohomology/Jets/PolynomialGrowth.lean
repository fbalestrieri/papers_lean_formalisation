import ConjectureE.GeometricCohomology.Jets.EntireFunctions
import Mathlib.Analysis.Polynomial.CauchyBound

/-! # Bounds for polynomial expressions and their algebraic roots -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter Polynomial
namespace Analytification.Connected

variable {m n d r : ℕ}

open scoped NNReal
variable {E : Type} [NormedAddCommGroup E] {f g : E → ℂ}

def PolynomialGrowth (f : E → ℂ) : Prop := ∃ d : ℕ, Growth d f

theorem Growth.mono (h : Growth d f) (hn : d ≤ n) : Growth n f := by
  obtain ⟨C,hC,hf⟩ := h
  exact ⟨C,hC,fun x => (hf x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_max_left ..) hn) hC)⟩

namespace PolynomialGrowth

theorem const (a : ℂ) : PolynomialGrowth (fun _ : E => a) :=
  ⟨0,‖a‖,norm_nonneg _,by simp⟩

theorem add (h : PolynomialGrowth f) (k : PolynomialGrowth g) :
    PolynomialGrowth (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  obtain ⟨M,hM,hf⟩ := ha.mono (le_max_left a b)
  obtain ⟨N,hN,hg⟩ := hb.mono (le_max_right a b)
  exact ⟨max a b,M+N,add_nonneg hM hN,fun z =>
    (norm_add_le ..).trans ((add_le_add (hf z) (hg z)).trans (add_mul ..).ge)⟩

theorem mul (h : PolynomialGrowth f) (k : PolynomialGrowth g) :
    PolynomialGrowth (fun x => f x * g x) := by
  obtain ⟨a,M,hM,hf⟩ := h
  obtain ⟨b,N,hN,hg⟩ := k
  refine ⟨a+b,M*N,mul_nonneg hM hN,fun z => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hf z) (hg z) (norm_nonneg _) (by positivity)

theorem power (h : PolynomialGrowth f) (n : ℕ) :
    PolynomialGrowth (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem norm (h : PolynomialGrowth f) : PolynomialGrowth (fun x => (‖f x‖ : ℂ)) := by
  obtain ⟨d,M,hM,hf⟩ := h
  exact ⟨d,M,hM,fun x => by simpa using hf x⟩

theorem finset_sum {ι : Type} (s : Finset ι) (f : ι → E → ℂ)
    (h : ∀ i, PolynomialGrowth (f i)) : PolynomialGrowth (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

theorem coord (i : Fin n) : PolynomialGrowth (fun z : Fin n → ℂ => z i) :=
  ⟨1,1,by norm_num,fun z => by
    rw [pow_one,one_mul]; exact (norm_le_pi_norm z i).trans (le_max_right ..)⟩

theorem eval (P : MvPolynomial (Fin n) ℂ) :
    PolynomialGrowth (fun z => MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact const _
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp => simp only [map_mul,MvPolynomial.eval_X]; exact hp.mul (coord i)

end PolynomialGrowth

def rootBound (P : Polynomial (PolyVec n)) (x : Vec n) : ℝ :=
  (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval x (P.coeff i)‖) + 1

theorem rootBound_nonneg (P : Polynomial (PolyVec n)) (x : Vec n) :
    0 ≤ rootBound P x := by unfold rootBound; positivity

theorem rootBound_growth (P : Polynomial (PolyVec n)) :
    PolynomialGrowth (fun x => (rootBound P x : ℂ)) := by
  simp only [rootBound,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_one]
  exact (PolynomialGrowth.finset_sum _ (fun i x => (‖MvPolynomial.eval x (P.coeff i)‖ : ℂ))
    (fun _ => (PolynomialGrowth.eval _).norm)).add (PolynomialGrowth.const _)

theorem root_norm_le {P : Polynomial (PolyVec n)} (h : P.Monic) (x : Vec n) (z : ℂ)
    (hz : evaluate P (x,z) = 0) : ‖z‖ ≤ rootBound P x := by
  let Q := P.map (MvPolynomial.eval x)
  have hQ : Q.Monic := h.map _
  have hr : Q.IsRoot z := by rw [IsRoot.def,eval_map]; exact hz
  have H := (hr.norm_lt_cauchyBound hQ.ne_zero).le
  rw [cauchyBound,hQ.leadingCoeff,nnnorm_one,div_one] at H
  have hu : (Finset.range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊) ≤
      ∑ i ∈ Finset.range Q.natDegree, ‖Q.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖Q.coeff i‖₊)
      (fun _ _ => zero_le) hi
  have H' := NNReal.coe_le_coe.mpr (H.trans (add_le_add_left hu 1))
  simpa only [Q,h.natDegree_map,coeff_map,NNReal.coe_sum,NNReal.coe_add,NNReal.coe_one,
    coe_nnnorm,rootBound] using H'

/-- An analytic function off an algebraic hypersurface, bounded by polynomial
growth even near the hypersurface, is rational. The square of the equation
clears all denominators. -/
theorem clear_polynomial (g : PolyVec n) {f : Vec n → ℂ}
    (h : ∀ x, MvPolynomial.eval x g ≠ 0 → AnalyticAt ℂ f x)
    (hb : PolynomialGrowth f) :
    ∃ P : PolyVec n, ∀ x, MvPolynomial.eval x P = MvPolynomial.eval x g ^ 2 * f x := by
  obtain ⟨d,hP⟩ := ((PolynomialGrowth.eval g).power 2).mul hb
  obtain ⟨e,he⟩ := hb
  refine linewise_polynomial ?_ hP
  intro x v
  let l := fun z : ℂ => x + z • v
  have hl : Differentiable ℂ l := by unfold l; fun_prop
  refine clear_zeros (g := fun z => MvPolynomial.eval (l z) g) ?_ ?_ (he.line x v)
  · intro z
    exact (holomorphic_eval g (l z)).differentiableAt.comp z (hl z)
  · intro z hz
    exact (h (l z) hz).differentiableAt.comp z (hl z)

end Analytification.Connected

end
end ConjectureE.GeometricCohomology.Jet
