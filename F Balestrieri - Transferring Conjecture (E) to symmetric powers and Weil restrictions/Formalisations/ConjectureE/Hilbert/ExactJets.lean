import ConjectureE.Hilbert.RootDenominator
import Mathlib.FieldTheory.Separable

/-! # Exactness of rational jets along reciprocal specializations -/

open Polynomial Filter Topology
namespace ConjectureE.Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {α : Type} {l : Filter α} {N : α → ℕ} {d : ℕ} {F : ℚ[X][X]}

theorem eventually_nonzero (hN : Tendsto N l atTop) {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ᶠ i in l, eval (N i : ℚ)⁻¹ p ≠ 0 := by
  have H := (inv_injective.comp (Nat.cast_injective (R := ℚ))).tendsto_cofinite
  exact (H.comp (hN.mono_right atTop_le_cofinite)).eventually
    (finite_setOf_isRoot hp).compl_mem_cofinite

theorem simple_root {K : Type} [CommRing K] {p : K[X]} (hp : p.Separable)
    {r : K} (hr : eval r p = 0) : IsUnit (eval r p.derivative) := by
  have h := IsCoprime.map (show IsCoprime p p.derivative from hp) (evalRingHom r)
  rw [coe_evalRingHom,hr,isCoprime_zero_left] at h
  exact h

def overReal (F : ℚ[X][X]) := F.map (mapRingHom (Rat.castHom ℝ))

theorem fibre_real_zero (F : ℚ[X][X]) :
    fibre (overReal F) 0 = (fibre F 0).map (Rat.castHom ℝ) := by
  simpa only [_root_.map_zero] using fibre_map F (Rat.castHom ℝ) 0

theorem root_real {r : ℚ} {n : ℕ} (h : eval r (fibre F (n : ℚ)⁻¹) = 0) :
    eval (r : ℝ) (fibre (overReal F) (n : ℝ)⁻¹) = 0 := by
  have e := eval_map_apply (p := fibre F (n : ℚ)⁻¹) (Rat.castHom ℝ) r
  rw [← fibre_map,h,_root_.map_zero] at e
  simpa only [Rat.coe_castHom,Rat.cast_inv,Rat.cast_natCast] using e

/-- Conditions on a line avoiding the finitely many candidate polynomial roots. -/
structure GoodLine (F : ℚ[X][X]) (d : ℕ) : Prop where
  monic : F.Monic
  sep : (fibre F 0).Separable
  degree : ∀ i, (F.coeff i).natDegree ≤ d
  excludes : ∀ r : ℚ, eval r (fibre F 0) = 0 → ∃ u, Jet F r d u ∧ eval u F ≠ 0

theorem GoodLine.simple (g : GoodLine F d) {z : ℝ}
    (h : eval z (fibre (overReal F) 0) = 0) :
    eval z (fibre (overReal F) 0).derivative ≠ 0 :=
  (simple_root (by rw [fibre_real_zero]; exact g.sep.map) h).ne_zero

theorem real_parameter (hN : Tendsto N l atTop) :
    Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN

/-- A rational simple limit forces the jet to become an exact polynomial
root. Both the jet and the roots have the same denominator bound. -/
theorem GoodLine.no_rational_limit [l.NeBot] (g : GoodLine F d) (hN : Tendsto N l atTop)
    {r : ℚ} (h : eval (r : ℝ) (fibre (overReal F) 0) = 0)
    {y : α → ℚ} (hy : Tendsto (fun a => (y a : ℝ)) l (𝓝 (r : ℝ)))
    (hr : ∀ᶠ a in l, eval (y a) (fibre F (N a : ℚ)⁻¹) = 0) : False := by
  have hc : eval r (fibre F 0) = 0 := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_zero,← Rat.coe_castHom,← eval_map_apply,← fibre_real_zero]
    exact h
  obtain ⟨u,j,ne⟩ := g.excludes r hc
  have H := ((root_denominator g.monic g.degree hN hr).sub
    (reciprocal_denominator hN j.degree))
  have L := (j.map (Rat.castHom ℝ)).limit (g.simple h) (real_parameter hN) hy
    (hr.mono fun _ ha => root_real ha)
  have he := H.zero_limit (by
    apply L.congr
    intro i
    have e := eval_map_apply (p := u) (Rat.castHom ℝ) (N i : ℚ)⁻¹
    simp only [Rat.coe_castHom,Rat.cast_inv,Rat.cast_natCast] at e
    rw [e,mul_sub])
  obtain ⟨i,hi,hu,hy',hi'⟩ :=
    ((hN.eventually (eventually_gt_atTop 0)).and
      ((eventually_nonzero hN ne).and (hr.and he))).exists
  have he' : y i = eval (N i : ℚ)⁻¹ u :=
    Rat.cast_injective (α := ℝ) (mul_left_cancel₀ (by positivity : (N i : ℝ)^d ≠ 0)
      (sub_eq_zero.mp hi'))
  rw [he',fibre_eval] at hy'
  exact hu hy'

/-- With d+1 shifts converging to the same simple root, interpolation
first makes the limit rational, and discreteness rules it out. -/
theorem GoodLine.no_cluster [l.NeBot] (g : GoodLine F d) (hN : Tendsto N l atTop)
    {z : ℝ} (h : eval z (fibre (overReal F) 0) = 0)
    (S : Finset ℕ) (hs : S.card = d+1) (v : ℕ → ℕ) (hv : Function.Injective v)
    (y : ℕ → α → ℚ) (hy : ∀ i ∈ S, Tendsto (fun a => (y i a : ℝ)) l (𝓝 z))
    (hr : ∀ i ∈ S, ∀ᶠ a in l, eval (y i a) (fibre F ((↑(N a + v i) : ℚ))⁻¹) = 0) :
    False := by
  obtain ⟨u,j⟩ := jets _ _ h (isUnit_iff_ne_zero.mpr (g.simple h)) d
  have ht (i : ℕ) : Tendsto (fun a => N a + v i) l atTop :=
    tendsto_atTop_mono (fun a => Nat.le_add_right (N a) (v i)) hN
  obtain ⟨r,rfl⟩ := rational_branch j (g.simple h) S hs (fun i => (v i : ℤ))
    (Int.ofNat_injective.comp hv) _ (real_parameter hN) (fun i a => (y i a : ℝ)) hy
    (by
      intro i hi
      filter_upwards [hr i hi] with a ha
      simpa only [Nat.cast_add,Int.cast_natCast] using root_real ha)
    (by
      intro i hi
      simpa only [Nat.cast_add,Int.cast_natCast] using
        root_denominator g.monic g.degree (ht i) (hr i hi))
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact g.no_rational_limit (ht i) h (hy i hi) (hr i hi)

end
end ConjectureE.Hilbert
