import Mathlib.FieldTheory.Galois.Basic

/-! # Galois action on the integral closure of the parameter ring -/

namespace ConjectureE.DivisionTheory.Division
noncomputable section

variable {K B : Type} [Field K] [Field B]
  (R : Type) [CommRing R] [Algebra R K] [Algebra K B]
  [Algebra R B] [IsScalarTower R K B]

def actClosure (σ : Gal(B/K)) : integralClosure R B ≃ₐ[R] integralClosure R B :=
  (σ.restrictScalars R).mapIntegralClosure

end
end ConjectureE.DivisionTheory.Division
