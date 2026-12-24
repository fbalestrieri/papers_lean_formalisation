import ConjectureE.Hilbert.UniversalLine
import ConjectureE.LocalApproximation.LocalBoxes

/-! # Preserving mixed local conditions along reciprocal progressions -/

open NumberField
namespace ConjectureE.Hilbert
open LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 135000
set_option maxRecDepth 3500

theorem finite_modulus (w : AbsoluteValue ℚ ℝ) (h : IsNonarchimedean w)
    (nt : w.IsNontrivial) : ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, D ∣ n → 1 ≤ w (↑(n+1)) := by
  obtain ⟨x,hx⟩ := nt.exists_abv_gt_one
  have hl : w x.den < 1 := by
    by_contra! hle
    have e := lt_of_lt_of_le hx (le_mul_of_one_le_right (w.nonneg x) hle)
    rw [← _root_.map_mul,Rat.mul_den_eq_num] at e
    exact e.not_ge h.apply_intCast_le_one
  refine ⟨x.den,x.den_pos,?_⟩
  rintro n ⟨k,rfl⟩
  have hk : w (↑(x.den * k)) < w 1 := by
    rw [Nat.cast_mul,_root_.map_mul,_root_.map_one]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) h.apply_natCast_le_one) hl
  rw [Nat.cast_add,Nat.cast_one,h.add_eq_right_of_lt hk,_root_.map_one]

theorem local_modulus (v : Place ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, D ∣ n → 1 ≤ rationalAbs v (↑(n+1)) := by
  cases v with
  | finite u =>
    apply finite_modulus _ _ (rationalAbs_nontrivial (.finite u))
    intro x y
    exact FinitePlaces.nonarchimedean (Rat.castHom (FinitePlaces.Completion u)) x y
  | real u hu =>
    refine ⟨1,one_pos,fun n _ => ?_⟩
    change 1 ≤ ‖Rat.castHom ℝ (↑(n+1))‖
    rw [Rat.coe_castHom]
    rw [Rat.cast_natCast,Real.norm_of_nonneg (by positivity),Nat.one_le_cast]
    exact Nat.succ_pos _
  | complex u hu =>
    exact False.elim ((InfinitePlace.not_isReal_iff_isComplex.mpr hu) (ArchPlaces.rational_real u))

theorem common_modulus (S : Set (Place ℚ)) (hS : S.Finite) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∀ v ∈ S, ‖(↑((↑(M*n+1) : ℚ)⁻¹) : v.FieldAt)‖ ≤ 1 := by
  classical
  choose D hd H using local_modulus
  let M := ∏ v ∈ hS.toFinset, D v
  refine ⟨M,Finset.prod_pos fun i _ => hd i,fun n v hv => ?_⟩
  have hm : D v ∣ M := Finset.dvd_prod_of_mem _ (hS.mem_toFinset.mpr hv)
  rw [Rat.cast_inv,norm_inv]
  exact inv_le_one_of_one_le₀ (H v _ (dvd_mul_of_dvd_left hm n))

variable {ι : Type} [Finite ι] {a : ι → ℚ}

theorem small_directions (B : LocalBox ι) (ha : B.holds a) :
    ∃ D : LocalBox ι, ∀ c, D.holds c → ∀ t : ℚ,
      (∀ v ∈ B.places, ‖(t : v.FieldAt)‖ ≤ 1) → B.holds (along a c t) := by
  classical
  letI := Fintype.ofFinite ι
  have H (v : Place ℚ) : ∃ ε : ℝ, 0 < ε ∧
      (v ∈ B.places → Metric.ball (localize a v) ε ⊆ B.sets v) := by
    by_cases h : v ∈ B.places
    · obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (B.opened v) _ (ha v h)
      exact ⟨ε,hε,fun _ => he⟩
    exact ⟨1,one_pos,fun hv => (h hv).elim⟩
  choose ε hε he using H
  refine ⟨⟨B.places,B.finite,fun v => Metric.ball 0 (ε v),fun _ => Metric.isOpen_ball,
    fun v => ⟨0,Metric.mem_ball_self (hε v)⟩⟩,?_⟩
  intro c hc t ht v hv
  have h : ‖localize c v‖ < ε v := by
    simpa only [Metric.mem_ball,dist_zero_right] using hc v hv
  apply he v hv
  rw [Metric.mem_ball,dist_eq_norm]
  have e : localize (along a c t) v - localize a v = (t : v.FieldAt) • localize c v := by
    funext i
    simp [localize,along,mul_comm]
  rw [e]
  exact (norm_smul_le _ _).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) (ht v hv)).trans_lt h)

end
end ConjectureE.Hilbert
