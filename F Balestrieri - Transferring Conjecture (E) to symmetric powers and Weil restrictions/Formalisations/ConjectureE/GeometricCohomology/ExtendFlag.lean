import ConjectureE.GeometricCohomology.RatioFibres

/-! # Combining smooth hypersurface flags -/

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
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {g : MvPolynomial (Fin (n+1)) k}

theorem Flag.single [GeometricallyIntegral p]
    [hp : SmoothOfRelativeDimension (m+1) p]
    {a : Y ⟶ X} [IsClosedImmersion a]
    [hs : SmoothOfRelativeDimension m (a ≫ p)] [gi : GeometricallyIntegral (a ≫ p)]
    (hc : Cut a j p g) (hg : g.IsHomogeneous d) :
    Flag j p d m a (Fin.cons g (Fin.elim0 : Fin 0 → Poly k)) := by
  have H := (Flag.start (d := d) (j := j) (m+1) hp inferInstance).step
    (l := a) inferInstance hg
  rw [Category.id_comp,Category.id_comp,Category.comp_id] at H
  exact H hc hs gi

/-- Adjoin a first smooth cut to a flag on the resulting hypersurface. -/
theorem Flag.extend [GeometricallyIntegral p]
    [hp : SmoothOfRelativeDimension (m+r+1) p]
    {a : Y ⟶ X} [IsClosedImmersion a] {b : D ⟶ Y}
    (H : Flag (a ≫ j) (a ≫ p) d m b F)
    (hc : Cut a j p g) (hg : g.IsHomogeneous d) :
    ∃ Q : Fin (r+1) → Poly k, Flag j p d m (b ≫ a) Q := by
  revert hp
  induction H with
  | start m hs gi =>
    intro hp
    rw [Category.id_comp]
    exact ⟨_,Flag.single (m := m) hc hg⟩
  | @step D D' r m b F H l cl f hom cut sm gi ih =>
    intro hp
    haveI : SmoothOfRelativeDimension (m+1+r+1) p := by
      rw [show m+1+r+1 = m+(r+1)+1 by omega]
      exact hp
    obtain ⟨Q,hQ⟩ := ih
    rw [Category.assoc]
    exact ⟨_,hQ.step cl hom (by rw [Category.assoc]; exact cut)
      (by rw [Category.assoc b]; exact sm) (by rw [Category.assoc b]; exact gi)⟩

end
end ConjectureE.GeometricCohomology
