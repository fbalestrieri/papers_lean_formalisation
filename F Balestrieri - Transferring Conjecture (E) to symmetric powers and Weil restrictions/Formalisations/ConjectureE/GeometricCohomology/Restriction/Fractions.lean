import ConjectureE.GeometricCohomology.EqualFlags
import ConjectureE.ProjectiveSpace.PolynomialCharts

/-! # Rational expressions in normalized projective stalk coordinates -/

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

def Fractions (c : 𝕜 →+* A) (v : Idx → A) : Prop :=
  ∀ a : A, ∃ P Q : Poly, IsUnit (eval₂Hom c v Q) ∧ eval₂Hom c v P = a * eval₂Hom c v Q

theorem Fractions.push {c : 𝕜 →+* A} {v : Idx → A} (h : Fractions c v)
    (b : A →+* B) (hb : Function.Surjective b) : Fractions (b.comp c) (b ∘ v) := by
  intro t
  obtain ⟨a,rfl⟩ := hb t
  obtain ⟨P,Q,hQ,hP⟩ := h a
  refine ⟨P,Q,?_,?_⟩
  · rw [← eval_comp]; exact hQ.map b
  · rw [← eval_comp,← eval_comp,hP,map_mul]

theorem chart_polynomial (i : Idx) (a : chartRing 𝕜 i) :
    ∃ P : Poly, eval₂Hom (chartConstants 𝕜 i) (coordinate 𝕜 i) P = a := by
  refine ⟨rename Subtype.val (dehomogenize i 𝕜 a),?_⟩
  rw [eval₂Hom_rename]
  exact DFunLike.congr_fun (chart_inverse i 𝕜).1 a

theorem fractions_localized (i : Idx) (M : Submonoid (chartRing 𝕜 i))
    [Algebra (chartRing 𝕜 i) A] [IsLocalization M A] :
    Fractions ((algebraMap (chartRing 𝕜 i) A).comp (chartConstants 𝕜 i))
      (algebraMap (chartRing 𝕜 i) A ∘ coordinate 𝕜 i) := by
  intro a
  obtain ⟨⟨p,q⟩,hpq⟩ := IsLocalization.surj M a
  obtain ⟨P,hP⟩ := chart_polynomial i p
  obtain ⟨Q,hQ⟩ := chart_polynomial i q.val
  refine ⟨P,Q,?_,?_⟩
  · rw [← eval_comp,hQ]; exact IsLocalization.map_units A q
  · rw [← eval_comp,← eval_comp,hP,hQ]; exact hpq.symm

theorem proj_fractions (x : Proj G) (i : Idx)
    (hi : x ∈ Proj.basicOpen G (MvPolynomial.X i)) :
    ∃ (c : 𝕜 →+* (Proj G).presheaf.stalk x) (v : Idx → (Proj G).presheaf.stalk x)
      (h : v i = 1),
      (Proj G).fromSpecStalk x = affinePoint c v i h ∧ Fractions c v := by
  have H : x ∈ (chartMap 𝕜 i).opensRange := by
    simpa only [chartMap,Proj.opensRange_awayι] using hi
  obtain ⟨y,rfl⟩ := H
  let R := chartRing 𝕜 i
  let S := (Spec (.of R)).presheaf.stalk y
  let π : chartRing 𝕜 i →+* S := (StructureSheaf.toStalk R y).hom
  let j := chartMap 𝕜 i
  let b := inv (j.stalkMap y)
  have he : (Spec (.of R)).fromSpecStalk y ≫ j =
      affinePoint (π.comp (chartConstants 𝕜 i)) (π ∘ coordinate 𝕜 i) i
        (by simp [coordinate_self]) := by
    rw [← affinePoint_natural (chartConstants 𝕜 i) (coordinate 𝕜 i) i (coordinate_self i) π,
      universal_coordinate,Spec.fromSpecStalk_eq']
    rfl
  have hf : Fractions (π.comp (chartConstants 𝕜 i)) (π ∘ coordinate 𝕜 i) :=
    fractions_localized (A := (structurePresheafInCommRingCat (chartRing 𝕜 i)).stalk y) i
      (PrimeSpectrum.asIdeal (R := chartRing 𝕜 i) y).primeCompl
  refine ⟨_,_,by simp [coordinate_self],?_,hf.push b.hom (ConcreteCategory.bijective_of_isIso b).2⟩
  rw [← affinePoint_natural (π.comp (chartConstants 𝕜 i)) (π ∘ coordinate 𝕜 i) i
    (by simp [coordinate_self]) b.hom,← he,← Scheme.SpecMap_stalkMap_fromSpecStalk]
  change _ = Spec.map b ≫ Spec.map (j.stalkMap y) ≫ _
  rw [← Spec.map_comp_assoc,show j.stalkMap y ≫ b = 𝟙 _ from IsIso.hom_inv_id _,Spec.map_id,
    Category.id_comp]

theorem stalk_fractions [IsClosedImmersion j] (x : X) (i : Idx)
    (hi : j x ∈ Proj.basicOpen G (MvPolynomial.X i)) :
    ∃ (c : 𝕜 →+* X.presheaf.stalk x) (v : Idx → X.presheaf.stalk x) (h : v i = 1),
      X.fromSpecStalk x ≫ j = affinePoint c v i h ∧ Fractions c v := by
  obtain ⟨c,v,hv,he,hf⟩ := proj_fractions (j x) i hi
  refine ⟨_,_,by simp [hv],?_,hf.push (j.stalkMap x).hom (j.stalkMap_surjective x)⟩
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk,he,
    ← affinePoint_natural c v i hv (j.stalkMap x).hom]
  rfl

end
end ConjectureE.GeometricCohomology.Adjunction
