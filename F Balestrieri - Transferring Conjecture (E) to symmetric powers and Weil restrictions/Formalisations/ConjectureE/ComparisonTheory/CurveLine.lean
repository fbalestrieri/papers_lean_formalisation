import ConjectureE.GeometricCohomology.Jets.EtaleCovering

/-! # The complex affine line and its open subsets -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

open Polynomial
abbrev line := Spec (.of (Polynomial ℂ))
abbrev lineMap : line ⟶ Spec CField := sp (algebraMap ℂ (Polynomial ℂ))

def complexLine : ℂ ≃ₜ (Polynomial ℂ →ₐ[ℂ] ℂ) where
  toFun := aeval
  invFun x := x Polynomial.X
  left_inv := aeval_X
  right_inv _ := Polynomial.algHom_ext (aeval_X _)
  continuous_toFun := continuous_character.mpr fun p => p.continuous_aeval
  continuous_invFun := eval_continuous _

theorem affine_point_equiv {A : Type} [CommRing A] [Algebra ℂ A]
    (p : Spec (.of A) ⟶ Spec CField) (hp : p = sp (algebraMap ℂ A)) :
    Function.Surjective (point (𝟙 _) ((Category.id_comp _).trans hp)) := by
  intro x
  exact point_morphism _ _ x ⟨_,rfl⟩

def linePoints : ℂ ≃ₜ Pt lineMap :=
  let e : (Polynomial ℂ →ₐ[ℂ] ℂ) ≃ₜ Pt lineMap :=
    (point_embedding (𝟙 line) (Category.id_comp lineMap)).isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr (Set.range_eq_univ.mpr (affine_point_equiv lineMap rfl))).trans
        (Homeomorph.Set.univ _))
  complexLine.trans e

theorem line_morphism (z : ℂ) :
    morphism (linePoints z) = sp (aeval (R := ℂ) z).toRingHom :=
  Category.comp_id _

end
end ConjectureE.ComparisonTheory.Curve
