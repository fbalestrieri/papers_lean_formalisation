import ConjectureE.Ultra.PseudoFinitePoints
import ConjectureE.Ultra.UltraExtensions

/-! # Pseudo-finite residue fields and their Frobenius automorphisms -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

/-- The properties of the residue field used to pass from geometric points
to finite Galois orbits. -/
structure PseudoFinite (F : Type) [Field F] where
  σ : Gal(AlgebraicClosure F/F)
  fixed : ∀ z, σ z = z → z ∈ (algebraMap F (AlgebraicClosure F)).range
  degree : ∀ {m : ℕ}, m ≠ 0 → ∃ (L : Type) (_ : Field L) (_ : Algebra F L)
    (_ : FiniteDimensional F L) (_ : IsGalois F L), Module.finrank F L = m
  points : ∀ {X : Scheme.{0}} (p : X ⟶ Spec (.of F)) [GeometricallyIntegral p]
    [LocallyOfFiniteType p], ∃ x : Spec (.of F) ⟶ X, x ≫ p = 𝟙 _

theorem pseudo_finite {U : Ultrafilter ℕ} (hu : U ≤ (atTop : Filter ℕ))
    (G : ℕ → Type) [∀ i, Field (G i)] [∀ i, Finite (G i)] [CharZero (Product U G)] :
    Nonempty (PseudoFinite (Product U G)) := by
  obtain ⟨σ,hσ⟩ := absolute_frobenius hu G
  exact ⟨⟨σ,hσ,fun hm => specified_degree U G hm,fun p _ _ => rational_point U G p⟩⟩

end
end ConjectureE.Ultra
