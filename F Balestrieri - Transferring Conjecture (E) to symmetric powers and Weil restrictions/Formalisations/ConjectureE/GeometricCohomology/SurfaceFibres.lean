import ConjectureE.GeometricCohomology.PureFibres

/-! # All parameter fibres of the common-curve graph -/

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

variable [IsClosedImmersion j] [IsClosedImmersion i] [IsProper p] [GeometricallyIntegral p]
    [GeometricallyIntegral (i ≫ p)] [hp : SmoothOfRelativeDimension (r+2) p]
    [hi' : SmoothOfRelativeDimension 1 (i ≫ p)] [Infinite k]

/-- Every fibre, including over a nonclosed point with residue field
K, is a closed two-dimensional intersection of r homogeneous sections
in the base change of the ambient variety. The extra equation gives
the base change of the common curve. -/
theorem fibre_surface (hj : j ≫ projectiveStructure k n = p)
    (hi : ZeroScheme i j p Q) (hQ : ∀ l, (Q l).IsHomogeneous d)
    (hd : 0 < d) (sq : IsPullback w q A.f t) :
    ConnectedSpace Y ∧ topologicalKrullDim Y = 2 ∧
      (∀ T : irreducibleComponents Y, topologicalKrullDim T.val = 2 ∧
        ∃ y ∈ T.val, A.β (w y) ∈ Set.range i) ∧
      ∃ (c : k →+* K) (s : Fin (r+1) → K) (l : Fin (r+1)) (h : s l = 1)
        (ht : t ≫ projectiveStructure k r = sp c)
        (J : pullback p (sp c) ⟶ Proj (projGrading K n)),
        t = affinePoint c s l h ∧ IsClosedImmersion J ∧
        J ≫ projectiveStructure K n = pullback.snd p (sp c) ∧
        IsClosedImmersion (A.fibreIn sq ht) ∧
        (∀ a, (fibreForms c Q s l a).IsHomogeneous d) ∧
        ZeroScheme (A.fibreIn sq ht) J (pullback.snd p (sp c)) (fibreForms c Q s l) ∧
        ∃ b : pullback (i ≫ p) (sp c) ⟶ Y, IsClosedImmersion b ∧
          b ≫ A.fibreIn sq ht = overMap i p (sp c) ∧
          Cut b (A.fibreIn sq ht ≫ J) q (MvPolynomial.map c (Q l)) := by
  haveI : SmoothOfRelativeDimension (1+1+r) p := by
    rw [show 1+1+r = r+2 by omega]
    exact hp
  obtain ⟨conn,dim,all⟩ := A.fibre_dimension hj hi hQ hd (m := 1) le_rfl sq
  obtain ⟨c,hc⟩ := sp_surjective (t ≫ projectiveStructure k r)
  obtain ⟨s,l,h,he⟩ := exists_coordinates c t hc.symm
  obtain ⟨J,hcJ,hJ,hJ',_⟩ := embedding_extension (sp c) p j hj
  exact ⟨conn,dim,all,c,s,l,h,hc.symm,J,he,hcJ,hJ,inferInstance,fibreForms_homogeneous hQ,
    A.fibre_equations hQ sq hc.symm he hJ hJ',A.common_cut hi hQ sq hc.symm he hJ hJ'⟩

theorem smooth_surface (hj : j ≫ projectiveStructure k n = p)
    (hi : ZeroScheme i j p Q) (hQ : ∀ l, (Q l).IsHomogeneous d)
    (hd : 0 < d) (sq : IsPullback w q A.f t) [Smooth q] :
    GeometricallyIntegral q ∧ SmoothOfRelativeDimension 2 q ∧ Variety q := by
  haveI : SmoothOfRelativeDimension (1+1+r) p := by
    rw [show 1+1+r = r+2 by omega]
    exact hp
  haveI := A.smooth_integral hj hi hQ hd (m := 1) le_rfl sq
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton q
  obtain ⟨a,hs⟩ := global_dimension q
  obtain ⟨_,dim,_,c,s,l,h,ht,J,_,hJ,he,_,_⟩ := A.fibre_surface hj hi hQ hd sq
  haveI := Infinite.of_injective c c.injective
  have hdim := field_dimension (n := a) q
  have ha : a = 2 := by exact_mod_cast hdim.symm.trans dim
  subst a
  exact ⟨inferInstance,hs,inferInstance,
    ⟨_,A.fibreIn sq ht ≫ J,inferInstance,by rw [Category.assoc,he,A.fibreIn_over]⟩,inferInstance⟩

end ProjectiveGraph

end
end ConjectureE.GeometricCohomology
