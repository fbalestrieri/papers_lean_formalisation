import ConjectureE.GeometricCohomology.ProjectiveFibres
import ConjectureE.GeometricCohomology.ProjectiveEquations

/-! # The complete-intersection equations after any field extension -/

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

variable {D D' Z Z' : Scheme.{0}} {r : ℕ}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
     {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {i : D ⟶ X} {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}

namespace ProjectiveGraph
variable (A : ProjectiveGraph j p Q)

variable {K : Type} [Field K] {c : k →+* K}
    {t : Spec (.of K) ⟶ Proj (projGrading k r)}
    {w : Y ⟶ A.Z} {q : Y ⟶ Spec (.of K)}
    {J : pullback p (sp c) ⟶ Proj (projGrading K n)}
    {s : Fin (r+1) → K} {l : Fin (r+1)} {h : s l = 1}

def fibreForms (c : k →+* K) (Q : Fin (r+1) → Poly k)
    (s : Fin (r+1) → K) (l : Fin (r+1)) (z : Fin r) : Poly K :=
  MvPolynomial.map c (Q (l.succAbove z)) -
    C (s (l.succAbove z)) * MvPolynomial.map c (Q l)

theorem fibreForms_homogeneous (hQ : ∀ l, (Q l).IsHomogeneous d)
    (a : Fin r) : (fibreForms c Q s l a).IsHomogeneous d := by
  apply ((hQ _).map _).sub
  simpa only [zero_add] using
    ((isHomogeneous_C _ (s (l.succAbove a))).mul ((hQ l).map c))

theorem fibreForms_eval {R : Type} [CommRing R] (b : K →+* R)
    (v : Fin (n+1) → R) (a : Fin r) :
    eval₂Hom b v (fibreForms c Q s l a) =
      eval₂Hom (b.comp c) v (Q (l.succAbove a)) -
        b (s (l.succAbove a)) * eval₂Hom (b.comp c) v (Q l) := by
  rw [fibreForms,map_sub,map_mul,eval₂Hom_C,Hypersurface.eval_map,Hypersurface.eval_map]

theorem fibre_equations [IsAffineHom j] (hQ : ∀ l, (Q l).IsHomogeneous d)
    (sq : IsPullback w q A.f t) (ht : t ≫ projectiveStructure k r = sp c)
    (he : t = affinePoint c s l h)
    (hJ : J ≫ projectiveStructure K n = pullback.snd p (sp c))
    (hJ' : J ≫ reduceScalars (sp c) n = pullback.fst p (sp c) ≫ j) :
    ZeroScheme (A.fibreIn sq ht) J (pullback.snd p (sp c)) (fibreForms c Q s l) := by
  intro R _ x b b' v a ha hx hx'
  have hb : b' = b := by
    apply sp_inj
    rw [← hx,← hJ,← Category.assoc,hx',affinePoint_over]
  subst b'
  have hv : (x ≫ baseGraph p ht) ≫ baseMap p r ≫ j = affinePoint (b.comp c) v a ha := by
    rw [Category.assoc,baseGraph,pullback.lift_fst_assoc,← hJ',← Category.assoc,hx']
    exact reduceScalars_affinePoint _ n b _ (sp_comp ..) v a ha
  have hs : (x ≫ baseGraph p ht) ≫ parameterMap p r =
      affinePoint (b.comp c) (b ∘ s) l (by simp [h]) := by
    rw [Category.assoc,baseGraph,pullback.lift_snd,← Category.assoc,hx,he,sp,affinePoint_natural]
  rw [factors_square (A.fibreIn_square sq ht),A.test hQ _ hv hs,Fin.forall_iff_succAbove l]
  simp only [Function.comp_apply,h,map_one,one_mul,true_and,fibreForms_eval,sub_eq_zero]

end ProjectiveGraph

end
end ConjectureE.GeometricCohomology
