import ConjectureE.GeometricCohomology.SpecialFlags

/-! # Ratios of a fixed tuple of homogeneous sections -/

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
    {t : ι → k} {u : Z ⟶ family ι p} {v : Z' ⟶ Z}
local notation "RatPoly" => MvPolynomial (Fin (n+1)) (MvPolynomial ι k)

variable {f g : MvPolynomial (Fin (n+1)) k} {i : ι}

/-- The equation on an affine chart of parameter space with the
denominator section g and numerator f. -/
def ratioForm (g f : Poly k) (i : ι) : RatPoly :=
  MvPolynomial.map C f - C (MvPolynomial.X i) * MvPolynomial.map C g

theorem ratio_hom (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d) (i : ι) :
    (ratioForm g f i).IsHomogeneous d := by
  apply (hf.map _).sub
  simpa only [zero_add] using ((isHomogeneous_C _ (MvPolynomial.X i)).mul (hg.map C))

theorem ratio_eval (g f : Poly k) (i : ι) (b : MvPolynomial ι k →+* A)
    (v : Fin (n+1) → A) :
    eval₂Hom b v (ratioForm g f i) =
      eval₂Hom (b.comp C) v f - b (MvPolynomial.X i) * eval₂Hom (b.comp C) v g := by
  rw [ratioForm,map_sub,map_mul,eval₂Hom_C,Hypersurface.eval_map,Hypersurface.eval_map]

def ratioTuple (g : Poly k) (F : Fin r → Poly k) := fun i => ratioForm g (F i) i

end
end ConjectureE.GeometricCohomology
