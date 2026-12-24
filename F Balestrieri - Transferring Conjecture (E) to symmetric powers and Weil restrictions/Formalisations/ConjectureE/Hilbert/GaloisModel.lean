import ConjectureE.Hilbert.IntegralResolvents

/-! # The obstruction to a proper image in the fibre of a Galois cover -/

open Polynomial MulAction
namespace ConjectureE.Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {ι : Type} {G : Type} [Group G] [Finite G]

abbrev Absolute := Gal(AlgebraicClosure ℚ/ℚ)

theorem rational_of_fixed (x : AlgebraicClosure ℚ) (h : ∀ σ : Absolute, σ x = x) :
    ∃ r : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) r = x := by
  letI : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr h

end
end ConjectureE.Hilbert
