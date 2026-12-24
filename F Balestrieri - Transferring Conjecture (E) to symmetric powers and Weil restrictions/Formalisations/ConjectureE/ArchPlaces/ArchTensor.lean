import ConjectureE.Core.Places

/-! # The real tensor product of a number field

Use mathlib's lattice basis to obtain the decomposition into the
precise real and complex embeddings used by `Place.FieldAt`.
-/

open NumberField InfinitePlace
open scoped TensorProduct
namespace ConjectureE.ArchPlaces
noncomputable section
variable (K : Type) [Field K] [NumberField K]

abbrev Index := {w : InfinitePlace K // w.IsReal} ⊕ {w : InfinitePlace K // w.IsComplex}

variable {K}

def atInfinity : Index K → Place K
  | .inl w => .real w.val w.property
  | .inr w => .complex w.val w.property

variable (K)

theorem rational_real (v : InfinitePlace ℚ) : v.IsReal :=
  Subsingleton.elim Rat.infinitePlace v ▸ Rat.isReal_infinitePlace

end
end ConjectureE.ArchPlaces
