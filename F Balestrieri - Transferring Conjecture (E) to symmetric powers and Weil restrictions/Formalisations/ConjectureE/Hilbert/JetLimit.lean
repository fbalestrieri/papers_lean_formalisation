import ConjectureE.Hilbert.PolynomialJets
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Asymptotics along a real branch at a simple root -/

open Polynomial Filter Topology
namespace ConjectureE.Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R S : Type} [CommRing R] [CommRing S]

/-- The Taylor polynomial after removing its constant term and
dividing by the displacement. -/
def divided (F : R[X][X]) (u : R[X]) := (taylor u F).divX

theorem divided_eval (F : R[X][X]) (u : R[X]) (x y : R) :
    eval (y - eval x u) (fibre (divided F u) x) * (y - eval x u) + eval x (eval u F) =
      eval y (fibre F x) := by
  let v := y - eval x u
  have H := congrArg (fun G : R[X][X] => eval v (fibre G x)) (divX_mul_X_add (taylor u F))
  dsimp only [fibre] at H
  rw [Polynomial.map_add,Polynomial.map_mul,map_X,map_C,eval_add,eval_mul,eval_X,
    eval_C,taylor_coeff_zero,map_taylor] at H
  exact H.trans (taylor_eval_sub _ _ _)

theorem divided_zero (F : R[X][X]) (u : R[X]) :
    eval 0 (fibre (divided F u) 0) = eval (eval 0 u) (fibre F 0).derivative := by
  rw [fibre_derivative,fibre_eval,fibre,eval_zero_map,divided,
    ← coeff_zero_eq_eval_zero,coeff_divX,zero_add,taylor_coeff_one]
  rfl

variable {α : Type} {l : Filter α}

theorem continuous_fibre (F : ℝ[X][X]) {x y : α → ℝ} {a b : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => eval (y i) (fibre F (x i))) l (𝓝 (eval b (fibre F a))) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [fibre,Polynomial.map_add,eval_add] at *
    exact hp.add hq
  | monomial n c =>
    simp only [fibre,map_monomial,eval_monomial]
    exact ((c.continuous.tendsto a).comp hx).mul (hy.pow n)

/-- For *any* roots tending to the same simple root at zero, the
polynomial approximation through order d has error o(t⁻ᵈ) at 1/t.
There is no need to select or differentiate analytic branches. -/
theorem Jet.limit {F : ℝ[X][X]} {u : ℝ[X]} {d : ℕ} {r : ℝ} (j : Jet F r d u)
    (hs : eval r (fibre F 0).derivative ≠ 0) {t y : α → ℝ}
    (ht : Tendsto t l atTop) (hy : Tendsto y l (𝓝 r))
    (hf : ∀ᶠ i in l, eval (y i) (fibre F (t i)⁻¹) = 0) :
    Tendsto (fun i => t i ^ d * (y i - eval (t i)⁻¹ u)) l (𝓝 0) := by
  obtain ⟨q,hq⟩ := j.order
  have hx := tendsto_inv_atTop_zero.comp ht
  have hu : Tendsto (fun i => eval (t i)⁻¹ u) l (𝓝 r) := j.center ▸ (u.continuous.tendsto _).comp hx
  have hd := continuous_fibre (divided F u) hx (hy.sub hu)
  rw [sub_self,divided_zero,j.center] at hd
  have hq' := (q.continuous.tendsto (0 : ℝ)).comp hx
  have H := ((hx.mul hq').neg).div hd hs
  rw [zero_mul,neg_zero,zero_div] at H
  apply H.congr'
  filter_upwards [hf,ht.eventually (eventually_gt_atTop 0),hd.eventually_ne hs] with i hi ti ni
  simp only [Function.comp_apply] at ni ⊢
  apply (div_eq_iff ni).mpr
  have e := (divided_eval F u (t i)⁻¹ (y i)).trans hi
  rw [hq,eval_mul,eval_pow,eval_X,pow_succ] at e
  have he := eq_neg_of_add_eq_zero_left e
  rw [mul_assoc,mul_comm (y i - _),he]
  have tn := ti.ne'
  rw [inv_pow]
  field_simp

end
end ConjectureE.Hilbert
