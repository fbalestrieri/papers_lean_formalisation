import Mathlib.NumberTheory.Ostrowski

/-! # Weak approximation for a finite family of absolute values

For pairwise inequivalent nontrivial absolute values, the diagonal map from
the field has dense image in the product of its copies with the corresponding
topologies.
-/

namespace ConjectureEGeometry
namespace Specialization

open Filter Set
open scoped Topology BigOperators

/-- Weak approximation for pairwise inequivalent nontrivial absolute values.
Mathlib's independent-element lemma gives cutoffs converging to one at
one place and zero at all the others. -/
theorem denseDiagonalWithAbs {K ι : Type*} [Field K] [Finite ι]
    (v : ι → AbsoluteValue K ℝ) (nontrivial : ∀ i, (v i).IsNontrivial)
    (inequivalent : Pairwise fun i j => ¬(v i).IsEquiv (v j)) :
    DenseRange (fun t : K => fun i => WithAbs.toAbs (v i) t) := by
  classical
  letI := Fintype.ofFinite ι
  intro z
  choose a bounds using AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv nontrivial inequivalent
  let y (n : ℕ) := ∑ i, (1 / (1 + (a i)⁻¹ ^ n)) * WithAbs.equiv (v i) (z i)
  have limit : Tendsto (fun n i => (WithAbs.equiv (v i)).symm (y n)) atTop (𝓝 z) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simp_rw [← Fintype.sum_pi_single i z, y, map_sum, map_mul]
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases h : i = j
    · rw [← h, Pi.single_eq_same]
      have small : v i (a i)⁻¹ < 1 := by
        simpa [← inv_pow, inv_lt_one_iff₀] using Or.inr (bounds i).1
      simpa using (WithAbs.tendsto_one_div_one_add_pow_nhds_one small).mul_const (z i)
    · rw [Pi.single_eq_of_ne (M := fun j => WithAbs (v j)) h (z j)]
      have large : 1 < v i (a j)⁻¹ := by
        rw [map_inv₀]
        refine one_lt_inv_iff₀.mpr ⟨(v i).pos_iff.2 ?_, (bounds j).2 i h⟩
        intro hz
        have impossible := (bounds j).1
        exact (not_lt_of_ge zero_le_one) (by simpa only [hz, map_zero] using impossible)
      have vanishes := (v i).tendsto_div_one_add_pow_nhds_zero large
      simp_rw [← WithAbs.norm_toAbs_eq] at vanishes
      simpa using (tendsto_zero_iff_norm_tendsto_zero.2 vanishes).mul_const
        ((WithAbs.equiv (v i)).symm (WithAbs.equiv (v j) (z j)))
  exact mem_closure_of_tendsto limit (Eventually.of_forall fun n => ⟨y n, rfl⟩)

end Specialization
end ConjectureEGeometry
