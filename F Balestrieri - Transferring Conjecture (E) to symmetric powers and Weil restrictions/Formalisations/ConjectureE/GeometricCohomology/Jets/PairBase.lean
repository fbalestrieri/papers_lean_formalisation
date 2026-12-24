import ConjectureE.GeometricCohomology.Jets.Frame
import ConjectureE.Ultra.TensorSpecialization

/-! # Lifting simultaneous systems through an integral linear solution space -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open MvPolynomial
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {A B R : Type}
  [CommRing A] [CommRing B] [CommRing R] {ι : Type} {n m d r : ℕ}

open scoped TensorProduct nonZeroDivisors

theorem tensor_integral (k A B : Type) [Field k] [IsAlgClosed k]
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra k A] [Algebra k B] :
    IsDomain (A ⊗[k] B) := by
  apply Ultra.domain_of_finite_domains
  intro E _ _ _
  let f : E →ₐ[k] k := IsAlgClosed.lift
  haveI : IsDomain (A ⊗[k] k) :=
    MulEquiv.isDomain _ (Algebra.TensorProduct.rid k k A).toMulEquiv
  exact Function.Injective.isDomain (Algebra.TensorProduct.map (AlgHom.id k A) f)
    (TensorProduct.map_injective_of_flat_flat (LinearMap.id : A →ₗ[k] A)
      f.toLinearMap Function.injective_id f.injective)

end
end ConjectureE.GeometricCohomology.Jet
