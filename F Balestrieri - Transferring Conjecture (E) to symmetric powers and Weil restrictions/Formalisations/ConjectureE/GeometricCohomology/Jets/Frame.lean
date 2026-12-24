import ConjectureE.GeometricCohomology.Jets.Chart
import Mathlib.RingTheory.Derivation.Lie

/-! # Commuting coordinate derivations on standard smooth charts -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open MvPolynomial
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {A B R : Type}
  [CommRing A] [CommRing B] [CommRing R] {ι : Type} {n m d r : ℕ}

open scoped KaehlerDifferential

structure Frame (k A : Type) [Field k] [CommRing A] [Algebra k A] (m : ℕ) where
  t : Fin m → A
  basis : Module.Basis (Fin m) A Ω[A⁄k]
  coord : ∀ i, basis i = KaehlerDifferential.D k A (t i)

namespace Frame

variable [Algebra k A]

theorem exists_frame (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [Nontrivial A] (m : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension m k A] :
    Nonempty (Frame k A m) := by
  obtain ⟨t,b,h⟩ := Hypersurface.cotangent_basis k A m
  exact ⟨⟨t,b,h⟩⟩

variable (C : Frame k A m)

def diff (i : Fin m) : Derivation k A A :=
  (C.basis.coord i).compDer (KaehlerDifferential.D k A)

theorem diff_t (i j : Fin m) : C.diff i (C.t j) = if i = j then 1 else 0 := by
  change C.basis.coord i (KaehlerDifferential.D k A (C.t j)) = _
  rw [← C.coord,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  simp only [eq_comm]

end Frame

end
end ConjectureE.GeometricCohomology.Jet
