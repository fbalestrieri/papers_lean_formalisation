import ConjectureE.Ultra.AffineSpecialization
import ConjectureE.Ultra.UltraPlanePoints

/-! # Density on affine curves over ultraproducts of finite fields -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

def PlanePoints (F : Type) [Field F] :=
  ∀ (R : Type) [CommRing R] [Algebra F[X] R] [Algebra F R] [IsScalarTower F F[X] R]
    [IsDomain R] [IsDomain (R ⊗[F] R)], PowerBasis F[X] R → DensePoints F R

end
end ConjectureE.Ultra
