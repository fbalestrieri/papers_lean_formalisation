import ConjectureE.GeometricCohomology.ProjectiveGraph

/-! # The homogeneous determinantal equations on affine test schemes -/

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

variable {i : D ⟶ X} {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}

namespace ProjectiveGraph
variable (A : ProjectiveGraph j p Q)

variable {D' : Type} [CommRing D']

theorem normalized_chart (c : k →+* D') (t : Fin (r+1) → D')
    (l : Fin (r+1)) (h : t l = 1) :
    sp (eval₂Hom c (t ∘ l.succAbove)) ≫ parameterChart k l = affinePoint c t l h := by
  have he : coordinates l (t ∘ l.succAbove) = t := by
    funext z
    refine Fin.succAboveCases l ?_ (fun _ => ?_) z
    · rw [coordinates_self,h]
    · rw [coordinates_other]
      rfl
  rw [parameterChart_point]
  simp only [he]

/-- Equations on every affine test with a normalized coordinate in
each factor, including tests over nonreduced rings. -/
theorem test [IsAffineHom j] (hQ : ∀ l, (Q l).IsHomogeneous d)
    (x : Spec (.of D') ⟶ parameterProduct p r)
    {c : k →+* D'} {v : Fin (n+1) → D'} {s : Fin (n+1)} {hv : v s = 1}
    {t : Fin (r+1) → D'} {l : Fin (r+1)} {ht : t l = 1}
    (hx : x ≫ baseMap p r ≫ j = affinePoint c v s hv)
    (hy : x ≫ parameterMap p r = affinePoint c t l ht) :
    Factors A.u x ↔ ∀ a, eval₂Hom c v (Q a) = t a * eval₂Hom c v (Q l) := by
  let e := eval₂Hom c (t ∘ l.succAbove)
  have he : e.comp C = c := RingHom.ext fun _ => eval₂Hom_C ..
  have H := chartIn_square p l
  obtain ⟨B⟩ := RatioChart.exists_chart (j := j) p hQ l
  obtain ⟨w,sq⟩ := A.chart l B
  have eq : x ≫ parameterMap p r = sp e ≫ parameterChart k l :=
    hy.trans (normalized_chart c t l ht).symm
  let y := H.lift x (sp e) eq
  have hf : y ≫ chartIn p l = x := H.lift_fst ..
  have hs : y ≫ second (Fin r) p = sp e := H.lift_snd ..
  have hj : y ≫ first (Fin r) p ≫ j = affinePoint c v s hv := by
    rw [← chartIn_base_assoc p l,← Category.assoc,hf,hx]
  rw [← hf,← factors_square sq,B.equations.test y hs hj,he,Fin.forall_iff_succAbove l]
  simp only [e,eval₂Hom_X',Function.comp_apply,numerators,ht,one_mul,true_and]

end ProjectiveGraph

end
end ConjectureE.GeometricCohomology
