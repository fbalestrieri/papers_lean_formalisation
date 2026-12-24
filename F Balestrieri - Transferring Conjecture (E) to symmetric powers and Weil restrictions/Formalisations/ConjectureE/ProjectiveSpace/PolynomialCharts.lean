import ConjectureE.ProjectiveSpace.NormalizedCoordinates
import ConjectureE.Infinitesimal.SquareZeroTriples

/-! # Polynomial coordinates and smoothness of projective space -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open ConjectureEGeometry.AuxiliaryProduct
namespace ConjectureE.ProjectiveSpace
open Infinitesimal MvPolynomial
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {n : ℕ} {R : Type} [One R] (i : Fin (n+1))

abbrev Other := {j : Fin (n+1) // j ≠ i}

/-- Coordinates of the standard chart with the pivot coordinate set to one. -/
def insertOne (v : Other i → R) (j : Fin (n+1)) : R := if h : j = i then 1 else v ⟨j,h⟩

@[simp] theorem insertOne_self (v : Other i → R) : insertOne i v i = 1 := by simp [insertOne]

@[simp] theorem insertOne_other (v : Other i → R) (j : Other i) :
    insertOne i v j.val = v j := by simp [insertOne,j.property]

variable (k : Type) [Field k]

def dehomogenize : chartRing k i →+* MvPolynomial (Other i) k :=
  fractionEval (eval₂Hom C (insertOne i X)) (by simp)

def homogenize : MvPolynomial (Other i) k →+* chartRing k i :=
  eval₂Hom (chartConstants k i) (fun j => coordinate k i j.val)

theorem chart_inverse :
    (homogenize i k).comp (dehomogenize i k) = RingHom.id _ ∧
    (dehomogenize i k).comp (homogenize i k) = RingHom.id _ := by
  have E : (homogenize i k).comp (eval₂Hom C (insertOne i X)) =
      eval₂Hom (chartConstants k i) (coordinate k i) := by
    refine MvPolynomial.ringHom_ext (by simp [homogenize]) (fun j => ?_)
    by_cases h : j = i
    · simp [h,coordinate_self]
    simp [homogenize,insertOne,h]
  constructor
  · simp only [dehomogenize,fractionEval_natural,E,coordinate_eval]
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply,homogenize,eval₂Hom_C]
    exact DFunLike.congr_fun (fractionEval_constants C (insertOne i X) i (by simp)) r
  · intro j
    simp only [RingHom.comp_apply,homogenize,eval₂Hom_X',dehomogenize,coordinate]
    rw [fractionEval_ratio i j.val (by simp),eval₂Hom_X',insertOne_other]
    rfl

instance dehomogenize_iso : IsIso (spec (dehomogenize i k)) := by
  refine ⟨spec (homogenize i k),?_,?_⟩
  · rw [spec_comp,(chart_inverse i k).2]
    exact Spec.map_id _
  · rw [spec_comp,(chart_inverse i k).1]
    exact Spec.map_id _

def polynomialChart :
    Spec (.of (MvPolynomial (Other i) k)) ⟶ Proj (projGrading k n) :=
  affinePoint C (insertOne i X) i (insertOne_self i X)

theorem polynomialChart_eq :
    polynomialChart i k = spec (dehomogenize i k) ≫ chartMap k i := rfl

instance polynomialChart_open : IsOpenImmersion (polynomialChart i k) := by
  rw [polynomialChart_eq]
  infer_instance

theorem polynomialChart_point {S : Type} [CommRing S] (c : k →+* S) (v : Other i → S) :
    spec (eval₂Hom c v) ≫ polynomialChart i k =
      affinePoint c (insertOne i v) i (insertOne_self i v) := by
  have hc : (eval₂Hom c v).comp C = c := RingHom.ext fun r => eval₂Hom_C _ _ _
  have hx : (eval₂Hom c v) ∘ insertOne i X = insertOne i v := by
    funext j
    by_cases h : j = i
    · simp [h]
    simp [insertOne,h]
  simp only [polynomialChart,spec,affinePoint_natural,hc,hx]

/-- Every standard chart is smooth over the field, including in dimension zero. -/
theorem smooth (n : ℕ) : Smooth (projectiveStructure k n) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (standardCover k n)).mpr
  intro i
  change Smooth (chartMap k i ≫ projectiveStructure k n)
  apply (MorphismProperty.cancel_left_of_respectsIso (@Smooth) (spec (dehomogenize i k)) _).mp
  rw [← Category.assoc,← polynomialChart_eq,polynomialChart,affinePoint_over]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMap k (MvPolynomial (Other i) k)))).mpr
      (RingHom.smooth_algebraMap.mpr (show Algebra.Smooth k (MvPolynomial (Other i) k) from {}))

end
end ConjectureE.ProjectiveSpace
