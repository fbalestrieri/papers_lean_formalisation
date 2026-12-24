import ConjectureE.GeometricCohomology.ExceptionalSmooth
import ConjectureE.GeometricCohomology.OpenGraph

/-! # Smooth total space and smooth fibres at general parameters -/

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

variable {i : D ⟶ X}

theorem parameter_dimension (k : Type) [Field k] (r : ℕ) :
    SmoothOfRelativeDimension r (ground (Fin r) k) := by
  simpa only [Fintype.card_fin] using
    (polynomial_dimension k (Fin r))

theorem Ratios.smooth_total [Mono u] [IsClosedImmersion i] [IsAffineHom j]
    [hp : SmoothOfRelativeDimension (m+r+1) p]
    [hs : SmoothOfRelativeDimension m (i ≫ p)]
    (H : Ratios u j g F) (hj : j ≫ projectiveStructure k n = p)
    (hi : ZeroScheme i j p (Fin.cons g F))
    (hg : g.IsHomogeneous d) (hF : ∀ l, (F l).IsHomogeneous d) (hd : 0 < d) :
    SmoothOfRelativeDimension (m+1+r) (projection u ≫ ground (Fin r) k) := by
  rw [dimAt_iff]
  intro z
  by_cases hz : ambient u z ∈ locus j g
  · have h := (H.exceptional_range hj hi hg hd).mpr hz
    obtain ⟨V,l,hl,hr,hs'⟩ := H.smooth_exceptional (m := m) hi hg hF h
    haveI := parameter_dimension k r
    exact ⟨V,l,hl,hr,by rw [← Category.assoc]; exact smoothOfRelativeDimension_comp (m+1) r _ _⟩
  · obtain ⟨V,l,hl,hr,ho⟩ := H.open_at hj hd hg hz
    refine ⟨V,l,hl,hr,?_⟩
    rw [← ambient_over,← Category.assoc,show m+1+r = m+r+1 by omega]
    exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (m+r+1)) hp _

end
end ConjectureE.GeometricCohomology
