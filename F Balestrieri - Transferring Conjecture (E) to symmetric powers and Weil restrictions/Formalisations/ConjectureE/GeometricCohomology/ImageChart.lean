import ConjectureE.GeometricCohomology.GraphClosure

/-! # Restricting a scheme-theoretic image to an open immersion -/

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

/-- If a map factors through an open chart, the ideal of its image
on that chart is the restriction of the global image ideal. -/
theorem image_on_open (g : X ⟶ Y) (j : Y ⟶ S) [IsOpenImmersion j] [QuasiCompact (g ≫ j)] :
    (g ≫ j).ker.comap j = g.ker := by
  have sq : IsPullback g (𝟙 X) j (g ≫ j) :=
    .of_vert_isIso_mono ⟨by rw [Category.id_comp]⟩
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _ sq U).symm

/-- Recognize the restriction of a global schematic image by a
closed immersion on the chart with a schematically dominant test. -/
theorem chart_of_image {g : X ⟶ S} [QuasiCompact g] {j : Y ⟶ S} [IsOpenImmersion j]
    {u : V ⟶ Y} [IsClosedImmersion u] {x : X ⟶ V} [IsSchemeTheoreticallyDominant x]
    (he : x ≫ u ≫ j = g) : ∃ w, IsPullback w u g.ker.subschemeι j := by
  have hk : g.ker = (u ≫ j).ker := by
    rw [← he,Scheme.Hom.ker_comp,x.ker_eq_bot,Scheme.IdealSheafData.map_bot]
  have h : g.ker.subschemeι.ker ≤ (u ≫ j).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι,hk]
  let w := IsClosedImmersion.lift g.ker.subschemeι (u ≫ j) h
  refine ⟨w,(isPullback_of_isClosedImmersion u _ w j
    (IsClosedImmersion.lift_fac ..).symm ?_).flip⟩
  haveI : QuasiCompact ((x ≫ u) ≫ j) := by rw [Category.assoc,he]; infer_instance
  rw [Scheme.IdealSheafData.ker_subschemeι,← he,← Category.assoc,image_on_open,
    Scheme.Hom.ker_comp,x.ker_eq_bot,Scheme.IdealSheafData.map_bot]

end
end ConjectureE.GeometricCohomology
