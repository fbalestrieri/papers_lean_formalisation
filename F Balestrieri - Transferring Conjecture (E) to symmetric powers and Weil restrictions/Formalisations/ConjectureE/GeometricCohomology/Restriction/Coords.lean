import ConjectureE.GeometricCohomology.Restriction.Fractions
import ConjectureE.GeometricCohomology.Restriction.Smooth

/-! # Specialization and change of normalized stalk coordinates -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology.Adjunction
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open scoped KaehlerDifferential
open KaehlerDifferential

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {𝕜 : Type} [Field 𝕜]
variable {X Y : Scheme.{0}} {u : Y ⟶ X}
  {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {n r : ℕ} {p : X ⟶ Spec (.of 𝕜)} {j : X ⟶ Proj (projGrading 𝕜 n)}
  {P : Fin r → MvPolynomial (Fin (n+1)) 𝕜}

local notation "G" => projGrading 𝕜 n
local notation "Idx" => Fin (n+1)
local notation "Poly" => MvPolynomial Idx 𝕜

/-- Normalized affine coordinates at a specified point of a closed
projective subscheme. -/
structure Coords (j : X ⟶ Proj G) (x : X) (i : Idx) where
  c : 𝕜 →+* X.presheaf.stalk x
  v : Idx → X.presheaf.stalk x
  pivot : v i = 1
  represents : X.fromSpecStalk x ≫ j = affinePoint c v i pivot
  fractions : Fractions c v

namespace Coords
variable {x y : X} {i l : Fin (n+1)}

theorem exists_coords [IsClosedImmersion j]
    (h : j x ∈ Proj.basicOpen G (MvPolynomial.X i)) : Nonempty (Coords j x i) := by
  obtain ⟨c,v,hi,he,hf⟩ := stalk_fractions x i h
  exact ⟨c,v,hi,he,hf⟩

theorem scalars (s : Coords j x i) (hj : j ≫ projectiveStructure 𝕜 n = p) :
    s.c = stalkScalar p x := by
  apply sp_inj
  rw [stalkScalar_spec,← hj,← Category.assoc,s.represents,affinePoint_over]

theorem scale (s : Coords j x i) (t : Coords j x l) :
    ∀ a, t.v a = t.v i * s.v a :=
  affinePoint_scale (s.represents.symm.trans t.represents)

abbrev ev (s : Coords j x i) := eval₂Hom s.c s.v

theorem scale_ev (s : Coords j x i) (t : Coords j x l)
    {d : ℕ} {P : Poly} (hP : P.IsHomogeneous d) :
    t.ev P = t.v i ^ d * s.ev P := by
  rw [ev,ev,show t.c = s.c from (t.scalars rfl).trans (s.scalars rfl).symm]
  exact eval_scale s.c s.v t.v (t.v i) (s.scale t) hP

theorem spec (s : Coords j x i) (t : Coords j y i) (h : x ⤳ y) :
    (X.presheaf.stalkSpecializes h).hom ∘ t.v = s.v := by
  apply affinePoint_injective (c := (X.presheaf.stalkSpecializes h).hom.comp t.c) (d := s.c)
    (i := i) (hi := by simp [t.pivot]) (hj := s.pivot)
  rw [← affinePoint_natural t.c t.v i t.pivot,← s.represents,← t.represents]
  change Spec.map (X.presheaf.stalkSpecializes h) ≫ _ = _
  rw [← Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

theorem spec_ev (s : Coords j x i) (t : Coords j y i) (h : x ⤳ y) (P : Poly) :
    (X.presheaf.stalkSpecializes h).hom (t.ev P) = s.ev P := by
  rw [ev,ev,eval_comp,s.spec t h,t.scalars rfl,s.scalars rfl,stalkScalar_specializes]

theorem mem (s : Coords j x i) {d : ℕ} (hd : 0 < d)
    {P : Poly} (hP : P.IsHomogeneous d) :
    j x ∈ Proj.basicOpen G P ↔ IsUnit (s.ev P) := by
  let z := IsLocalRing.closedPoint (X.presheaf.stalk x)
  have he : j x = (X.fromSpecStalk x ≫ j) z :=
    congrArg j Scheme.fromSpecStalk_closedPoint.symm
  rw [he,s.represents]
  change z ∈ affinePoint s.c s.v i s.pivot ⁻¹ᵁ Proj.basicOpen G P ↔ _
  rw [affinePoint_homogeneous _ _ _ _ hd hP]
  exact IsLocalRing.notMem_maximalIdeal

end Coords

end
end ConjectureE.GeometricCohomology.Adjunction
