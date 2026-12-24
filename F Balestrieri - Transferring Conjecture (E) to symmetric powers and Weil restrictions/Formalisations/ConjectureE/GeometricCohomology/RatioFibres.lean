import ConjectureE.GeometricCohomology.RatioTest

/-! # Scheme-theoretic fibres of the ratio projection -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial (Fin r) k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {t₀ : Fin r → k} {w : D ⟶ Z} {q : D ⟶ Spec (.of k)}

theorem Flag.precompose (H : Flag j p d m a F) (hr : 0 < r)
    (e : D' ⟶ D) [IsIso e] : Flag j p d m (e ≫ a) F := by
  cases H with
  | start => exact False.elim (Nat.lt_irrefl _ hr)
  | @step D D'' r m b F h l cl f hom cut sm gi =>
    have cut' : Cut (e ≫ l) (b ≫ j) (b ≫ p) f := by
      intro A _ x t c v i hv hx hc B _ z
      rw [← cut A x t c v i hv hx hc B z]
      constructor
      · rintro ⟨y,hy⟩
        exact ⟨y ≫ e,(Category.assoc ..).trans hy⟩
      · rintro ⟨y,hy⟩
        exact ⟨y ≫ inv e,by rw [Category.assoc,IsIso.inv_hom_id_assoc,hy]⟩
    rw [← Category.assoc]
    refine h.step inferInstance hom cut' ?_ ?_
    · rw [Category.assoc]
      exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension m) sm e
    · rw [Category.assoc]
      have sq : IsPullback e (e ≫ l ≫ b ≫ p) (l ≫ b ≫ p) (𝟙 _) :=
        .of_horiz_isIso ⟨by rw [Category.comp_id]⟩
      exact MorphismProperty.of_isPullback sq gi

end
end ConjectureE.GeometricCohomology
