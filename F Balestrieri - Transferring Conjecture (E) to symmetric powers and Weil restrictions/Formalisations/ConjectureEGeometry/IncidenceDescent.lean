import ConjectureEGeometry.MarkedFibre

/-! # Degree of a marked incidence fibre by scalar extension

Tensor associativity identifies the scalar extension of the marked fibre with
the fibre over the larger field. A split tuple of distinct points computes its
rank as the number of labels.
-/
open scoped TensorProduct
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u
variable {k A K L : Type u} [Field k] [CommRing A] [Algebra k A] {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Field K] [Field L] [Algebra K L] [Algebra k L] (t : ι → A →ₐ[k] L)
variable [Algebra (invariantRing k A ι) K] [Algebra (invariantRing k A ι) L]
    [IsScalarTower (invariantRing k A ι) K L]
    (agree : ∀ q : invariantRing k A ι, algebraMap (invariantRing k A ι) L q = evaluate t q.val)
local notation "D" => invariantRing k A ι
attribute [local instance] markedAlgebra markedScalars

abbrev scalarFibreEquiv (i : ι) :
    L ⊗[K] (geometricFibre (k := k) (A := A) (L := K) i) ≃ₐ[L] geometricFibre (k := k) (A := A) (L := L) i :=
  Algebra.TensorProduct.cancelBaseChange D K L L (markedRing k A ι i)

variable [Infinite k] (ht : Function.Injective t) (i : ι)

include agree ht in
theorem markedFibre_finrank : Module.finrank K (geometricFibre (k := k) (A := A) (L := K) i) = Fintype.card ι := by
  let e := (scalarFibreEquiv (k := k) (A := A) (K := K) (L := L) i).trans (markedFibreEquiv t i agree ht)
  letI : Module.Free K (geometricFibre (k := k) (A := A) (L := K) i) := Module.Free.of_divisionRing K _
  rw [← Module.finrank_baseChange (R := L) (S := K), e.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]

end
end ConjectureEGeometry.AffineSymmetricPower
