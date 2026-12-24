import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.NormTrace

/-! # The constant finite extension of a formal disc -/

open scoped PowerSeries
open Module
namespace ConjectureE.Disc
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (F L : Type) [Field F] [Field L] [Algebra F L]

open PowerSeries

theorem seriesScalars : IsScalarTower F F⟦X⟧ L⟦X⟧ := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_eq, algebraMap_apply'', map_C]

theorem coeff_const_smul (v : F⟦X⟧) (y : L) (n : ℕ) :
    coeff n (v • C y) = coeff n v • y := by
  rw [Algebra.smul_def, algebraMap_apply'', coeff_mul_C, coeff_map, Algebra.smul_def]

theorem residue_map (v : F⟦X⟧) :
    constantCoeff (algebraMap F⟦X⟧ L⟦X⟧ v) = algebraMap F L (constantCoeff v) := by
  simp only [← coeff_zero_eq_constantCoeff_apply, algebraMap_apply'', coeff_map]

theorem maximal : IsLocalRing.maximalIdeal L⟦X⟧ = Ideal.span {X} := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_ne_iff, Ideal.mem_span_singleton, X_dvd_iff]

variable {ι : Type} [Fintype ι] (b : Basis ι F L)

theorem independent : LinearIndependent F⟦X⟧ (fun i => C (b i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  apply PowerSeries.ext
  intro n
  have hn := congrArg (coeff n) h
  simp only [map_sum, coeff_const_smul, map_zero] at hn
  rw [map_zero]
  exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hn i

theorem expansion (z : L⟦X⟧) :
    ∑ i, (mk fun n => b.repr (coeff n z) i) • C (b i) = z := by
  apply PowerSeries.ext
  intro n
  simp only [map_sum, coeff_const_smul, coeff_mk, b.sum_repr]

def basis : Basis ι F⟦X⟧ L⟦X⟧ :=
  Basis.mk (independent F L b) (by
    intro z _
    rw [← expansion F L b z]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))))

variable [Module.Finite F L]

theorem finite : Module.Finite F⟦X⟧ L⟦X⟧ :=
  Module.Finite.of_basis (basis F L (Module.finBasis F L))

theorem free : Module.Free F⟦X⟧ L⟦X⟧ :=
  Module.Free.of_basis (basis F L (Module.finBasis F L))

theorem rank : finrank F⟦X⟧ L⟦X⟧ = finrank F L :=
  (finrank_eq_card_basis (basis F L (Module.finBasis F L))).trans (Fintype.card_fin _)

end
end ConjectureE.Disc
