import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.GradedAlgebra.Radical

/-! # Evaluating series at a homogeneous equation -/

open PowerSeries DirectSum
namespace ConjectureE.ConnectedSections
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {S R : Type} [CommRing S] [CommRing R] {σ : Type} [SetLike σ R] [AddSubgroupClass σ R]
    (G : ℕ → σ) [GradedRing G]

/-- Record the homogeneous components as coefficients of a single series. -/
def scale : R →+* R⟦X⟧ where
  toFun r := PowerSeries.mk fun i => (decompose G r i : R)
  map_zero' := by ext i; simp
  map_one' := by
    ext i
    rw [coeff_mk,coeff_one]
    by_cases h : i = 0
    · rw [if_pos h,h]; exact decompose_of_mem_same G (SetLike.one_mem_graded G)
    · rw [if_neg h]; exact decompose_of_mem_ne G (SetLike.one_mem_graded G) (Ne.symm h)
  map_add' r s := by ext i; simp only [map_add,coeff_mk,decompose_add]; rfl
  map_mul' r s := by
    classical
    ext i
    simp only [coeff_mk,decompose_mul,coe_mul_apply G,coeff_mul]
    apply Finset.sum_subset
    · intro p hp
      exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
    · intro p hp hn
      simp only [Finset.mem_filter,Finset.mem_antidiagonal.mp hp,and_true,
        Finset.mem_product,DFinsupp.mem_support_iff] at hn
      by_cases h : decompose G r p.1 = 0
      · simp [h]
      · simp [not_not.mp (fun h' => hn ⟨h,h'⟩)]

theorem scale_coeff (r : R) (i : ℕ) : coeff i (scale G r) = (decompose G r i : R) :=
  coeff_mk i (fun j => (decompose G r j : R))

theorem scale_homogeneous {r : R} {n : ℕ} (h : r ∈ G n) :
    scale G r = C r * X ^ n := by
  ext i
  rw [scale_coeff,coeff_C_mul,coeff_X_pow]
  by_cases e : i = n
  · rw [if_pos e,mul_one,e,decompose_of_mem_same G h]
  · rw [if_neg e,mul_zero,decompose_of_mem_ne G h (Ne.symm e)]

theorem scale_reflects {I : Ideal R} {r : R}
    (h : PowerSeries.map (Ideal.Quotient.mk I) (scale G r) = 0) : r ∈ I := by
  classical
  have H (i : ℕ) : (decompose G r i : R) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← scale_coeff,← PowerSeries.coeff_map,h,map_zero]
  exact (sum_support_decompose G r) ▸ I.sum_mem fun i _ => H i

theorem scale_preserves {I : Ideal R} (hI : I.IsHomogeneous G) {r : R} (h : r ∈ I) :
    PowerSeries.map (Ideal.Quotient.mk I) (scale G r) = 0 := by
  ext i
  rw [PowerSeries.coeff_map,scale_coeff,map_zero,Ideal.Quotient.eq_zero_iff_mem]
  exact hI i h

theorem scale_inj : Function.Injective (scale G) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro r hr
  exact scale_reflects G (I := ⊥) (r := r) (by rw [hr,map_zero])

theorem scale_dvd {f r : R} {n : ℕ} (hf : f ∈ G n)
    (h : scale G f ∣ scale G r) : f ∣ r := by
  rw [← Ideal.mem_span_singleton]
  apply scale_reflects G
  obtain ⟨z,hz⟩ := h
  rw [hz,scale_homogeneous G hf,map_mul,map_mul,PowerSeries.map_C,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f)),map_zero,
    zero_mul,zero_mul]

open PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology in
theorem evaluate_series (h : S →+* R) {f : R} {n : ℕ} (hf : f ∈ G n) (hn : 0 < n) :
    ∃ ρ : S⟦X⟧ →+* R⟦X⟧, (∀ z, ρ (C z) = scale G (h z)) ∧ ρ X = scale G f := by
  letI : UniformSpace S := ⊥
  letI : UniformSpace R := ⊥
  haveI : DiscreteTopology R := ⟨rfl⟩
  haveI : DiscreteTopology S := ⟨rfl⟩
  haveI : IsLinearTopology R⟦X⟧ R⟦X⟧ :=
    inferInstanceAs (IsLinearTopology (MvPowerSeries Unit R) (MvPowerSeries Unit R))
  have cont : Continuous ((scale G).comp h) := continuous_of_discreteTopology
  have H : HasEval (scale G f) := by
    obtain ⟨z,hz⟩ := (X_dvd_iff.mpr (show constantCoeff (scale G f) = 0 by
      rw [← coeff_zero_eq_constantCoeff,scale_coeff,decompose_of_mem_ne G hf hn.ne']))
    rw [hz]
    exact HasEval.X.mul_right z
  refine ⟨eval₂Hom cont H,fun z => ?_,?_⟩
  · rw [coe_eval₂Hom,eval₂_C]
    rfl
  · rw [coe_eval₂Hom,eval₂_X]

end
end ConjectureE.ConnectedSections
