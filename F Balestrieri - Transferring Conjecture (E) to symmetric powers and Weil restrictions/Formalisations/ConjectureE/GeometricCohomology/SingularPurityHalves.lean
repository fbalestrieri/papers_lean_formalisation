import ConjectureE.GeometricCohomology.SingularPurityProduct

/-! # Two opposite half-spaces in the punctured normal space -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Purity

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}

open Cohomology Excision SingularSheaf
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

variable {a b c : ℕ}

open Metric
open scoped unitInterval
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev half (F : Type) [Zero F] (e : ℝ) : Set (ℝ × F) :=
  {v | v.2 ≠ 0 ∨ 0 < e * v.1}

theorem half_open (F : Type) [NormedAddCommGroup F] (e : ℝ) : IsOpen (half F e) :=
  (isOpen_ne_fun continuous_snd continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))

def halves (F : Type) [NormedAddCommGroup F] :
    Cover (punct (ℝ × F)) (half F 1) (half F (-1)) (slice ℝ F) where
  left := half_open F _
  right := half_open F _
  union x := by
    change x ≠ 0 ↔ (x.2 ≠ 0 ∨ 0 < 1 * x.1) ∨ (x.2 ≠ 0 ∨ 0 < -1 * x.1)
    constructor
    · intro h
      by_cases he : x.2 = 0
      · rcases lt_or_gt_of_ne (show x.1 ≠ 0 from fun e => h (Prod.ext e he)) with hl|hl
        · exact .inr (.inr (by linarith))
        exact .inl (.inr (by linarith))
      exact .inl (.inl he)
    rintro h rfl
    simp at h
  inter x := by
    change x.2 ≠ 0 ↔ (x.2 ≠ 0 ∨ 0 < 1 * x.1) ∧ (x.2 ≠ 0 ∨ 0 < -1 * x.1)
    constructor
    · exact fun h => ⟨.inl h,.inl h⟩
    rintro ⟨h|h,k|k⟩ <;> first | assumption | linarith

theorem half_contractible (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : ℝ} (he : e ≠ 0) : ContractibleSpace (half F e) := by
  have hh : (e,(0 : F)) ∈ half F e := .inr (mul_self_pos.mpr he)
  apply StarConvex.contractibleSpace (x := (e,(0 : F))) _ ⟨_,hh⟩
  intro v hv a b ha hb hab
  rcases hb.eq_or_lt with h|h
  · subst b
    rw [add_zero] at hab
    simpa [hab] using hh
  rcases hv with hv|hv
  · left
    change a • (0 : F) + b • v.2 ≠ 0
    rw [smul_zero,zero_add]
    exact smul_ne_zero h.ne' hv
  right
  change 0 < e * (a * e + b * v.1)
  rw [mul_add,mul_left_comm e a,mul_left_comm e b]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha (mul_self_nonneg e)) (mul_pos h hv)

theorem punctured_one_prod [FiniteDimensional ℝ F] (hf : 1 < finrank ℝ F)
    (K : Type) [Field K] : Subsingleton (Singular (space (punct (ℝ × F))) K 1) := by
  haveI := half_contractible F (one_ne_zero : (1 : ℝ) ≠ 0)
  haveI := half_contractible F (by norm_num : (-1 : ℝ) ≠ 0)
  haveI := slice_connected (E := ℝ) hf
  exact (halves F).square.one_zero (halves F).comm K

def suspend (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Type) [Field K] (n : ℕ) :
    Singular (space (punct F)) K (n+1) ≃ₗ[K] Singular (space (punct (ℝ × F))) K (n+2) := by
  haveI := half_contractible F (one_ne_zero : (1 : ℝ) ≠ 0)
  haveI := half_contractible F (by norm_num : (-1 : ℝ) ≠ 0)
  exact (LinearEquiv.ofBijective _ (normal_bijective ℝ F K (n+1))).trans
    (Lefschetz.Support.suspension (halves F) K n)

end Node.Purity

end
end ConjectureE.GeometricCohomology
