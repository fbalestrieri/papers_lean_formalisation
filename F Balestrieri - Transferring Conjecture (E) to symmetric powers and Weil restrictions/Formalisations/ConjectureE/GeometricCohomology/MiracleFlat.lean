import Mathlib.Algebra.Algebra.Rat
import ConjectureE.GeometricCohomology.RegularFibre
import ConjectureE.GeometricCohomology.RegularLocal
import Mathlib.RingTheory.RingHom.Etale

/-! # Miracle flatness for finite projections of étale charts -/

namespace ConjectureE.GeometricCohomology.Parameters
noncomputable section

open RingTheory.Sequence IsLocalRing Polynomial
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {x y : R} {u v : List R}
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {n : ℕ}

local notation "Poly" => MvPolynomial (Fin n) k

/-- A finite map to affine space is flat if the source admits flat
coordinates of the same dimension, even unrelated to the finite map. -/
theorem finite_flat [IsAlgClosed k] [CharZero k] (f g : Poly →ₐ[k] A)
    (hf : f.toRingHom.Finite) (hg : g.toRingHom.Flat) : f.toRingHom.Flat := by
  letI := f.toRingHom.toAlgebra
  haveI : Module.Finite Poly A := hf
  letI : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  change Module.Flat Poly A
  apply flat_of_sequences
  intro m hm
  obtain ⟨u, hlen, hu⟩ := point_parameters m
  haveI := finite_fibre f hf m
  obtain ⟨v, hlen', hv, hle⟩ := finite_parameters g hg (m.map f)
  exact ⟨u, v, hu, hv, hlen'.trans hlen.symm, hle⟩

theorem finite_flat_etale [IsAlgClosed k] [CharZero k] (f g : Poly →ₐ[k] A)
    (hf : f.toRingHom.Finite) (hg : g.toRingHom.Etale) : f.toRingHom.Flat := by
  apply finite_flat f g hf
  letI := g.toRingHom.toAlgebra
  haveI : Algebra.Etale Poly A := hg
  exact Algebra.Smooth.flat Poly A

end
end ConjectureE.GeometricCohomology.Parameters
