import ConjectureE.GeometricCohomology.Restriction.AnalyticCut

/-! # Weak Lefschetz for arbitrary complete intersections of a very ample power -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

open ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)} [IsClosedImmersion j]
    {i : Y ⟶ X} {F : Fin r → MvPolynomial (Fin (n+1)) ℂ}

theorem flag_restriction (h : Flag j p d m i F) (hj : j ≫ projectiveStructure ℂ n = p)
    (hi : i ≫ p = q) (hm : 2 ≤ m) (hd : 0 < d) :
    Weak.Restriction (overHom i hi) := by
  induction h with
  | start =>
    rw [Category.id_comp] at hi
    subst q
    refine Weak.Restriction.iso (𝟙 _) ?_ ?_ <;> ext x <;> exact Category.comp_id _
  | @step D D' r m v F prev l cl f hf cut sm gi ih =>
    haveI := prev.closed
    haveI := prev.smooth
    have hl : l ≫ v ≫ p = q := (Category.assoc ..).symm.trans hi
    haveI : SmoothOfRelativeDimension m q := hl ▸ sm
    have hv : (v ≫ j) ≫ projectiveStructure ℂ n = v ≫ p := by rw [Category.assoc,hj]
    rw [over_comp v l rfl hl hi]
    exact (ih rfl (by omega)).comp (cut_restriction hv hl hm hd hf cut)

end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
