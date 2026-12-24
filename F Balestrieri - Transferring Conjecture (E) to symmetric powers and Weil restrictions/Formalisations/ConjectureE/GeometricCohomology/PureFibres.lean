import ConjectureE.GeometricCohomology.CommonCut
import ConjectureE.GeometricCohomology.PureIntersections

/-! # Pure connected complete-intersection fibres over arbitrary extensions -/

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
    [GeometricallyIntegral (i ≫ p)] [hp : SmoothOfRelativeDimension (m+1+r) p]
    [hi' : SmoothOfRelativeDimension m (i ≫ p)]

/-- The expected dimension holds for every irreducible component,
including those of singular fibres. Every component meets the common
positive-degree section. -/
theorem fibre_pure [Infinite K] (hi : ZeroScheme i j p Q)
    (hQ : ∀ l, (Q l).IsHomogeneous d) (hd : 0 < d) (hm : 1 ≤ m)
    (sq : IsPullback w q A.f t) (ht : t ≫ projectiveStructure k r = sp c)
    (he : t = affinePoint c s l h)
    [IsClosedImmersion J]
    (hJ : J ≫ projectiveStructure K n = pullback.snd p (sp c))
    (hJ' : J ≫ reduceScalars (sp c) n = pullback.fst p (sp c) ≫ j) :
    ConnectedSpace Y ∧ topologicalKrullDim Y = ↑(m+1) ∧
      ∀ T : irreducibleComponents Y, topologicalKrullDim T.val = ↑(m+1) ∧
        ∃ y ∈ T.val, A.β (w y) ∈ Set.range i := by
  obtain ⟨b,hb,hb',hc⟩ := A.common_cut hi hQ sq ht he hJ hJ'
  have H := A.fibre_equations hQ sq ht he hJ hJ'
  haveI := pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := p)) K (sp c)
  haveI := pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := i ≫ p)) K (sp c)
  haveI := dimension_on_pullback (IsPullback.of_hasPullback p (sp c)) hp
  haveI : SmoothOfRelativeDimension m (b ≫ q) := by
    rw [← A.fibreIn_over sq ht,← Category.assoc,hb',overMap,pullback.lift_snd]
    exact dimension_on_pullback (.of_hasPullback (i ≫ p) (sp c)) hi'
  have hc' : Cut b (A.fibreIn sq ht ≫ J) (A.fibreIn sq ht ≫ pullback.snd p (sp c))
      (MvPolynomial.map c (Q l)) := by rwa [A.fibreIn_over]
  haveI : SmoothOfRelativeDimension m (b ≫ A.fibreIn sq ht ≫ pullback.snd p (sp c)) := by
    rw [A.fibreIn_over]
    infer_instance
  obtain ⟨conn,dim,all⟩ := H.pure_connected hJ hc' ((hQ l).map c)
    (fibreForms_homogeneous hQ) hd hm
  refine ⟨conn,dim,fun T => ⟨(all T).1,?_⟩⟩
  obtain ⟨_,hy,z,rfl⟩ := (all T).2
  have e : b ≫ w ≫ A.β = pullback.fst (i ≫ p) (sp c) ≫ i := by
    rw [← A.fibreIn_base sq ht,← Category.assoc,hb',overMap,pullback.lift_fst]
  exact ⟨b z,hy,_,congrArg (fun a => a z) e.symm⟩

/-- The asserted dimension and connectedness work over any field
extension of the original infinite field, for all parameter points. -/
theorem fibre_dimension [Infinite k] (hj : j ≫ projectiveStructure k n = p)
    (hi : ZeroScheme i j p Q) (hQ : ∀ l, (Q l).IsHomogeneous d)
    (hd : 0 < d) (hm : 1 ≤ m) (sq : IsPullback w q A.f t) :
    ConnectedSpace Y ∧ topologicalKrullDim Y = ↑(m+1) ∧
      ∀ T : irreducibleComponents Y, topologicalKrullDim T.val = ↑(m+1) ∧
        ∃ y ∈ T.val, A.β (w y) ∈ Set.range i := by
  obtain ⟨c,hc⟩ := sp_surjective (t ≫ projectiveStructure k r)
  haveI := Infinite.of_injective c c.injective
  obtain ⟨s,l,h,he⟩ := exists_coordinates c t hc.symm
  obtain ⟨J,_,hJ,hJ',_⟩ := embedding_extension (sp c) p j hj
  exact A.fibre_pure hi hQ hd hm sq hc.symm he hJ hJ'

theorem smooth_integral [Infinite k] (hj : j ≫ projectiveStructure k n = p)
    (hi : ZeroScheme i j p Q) (hQ : ∀ l, (Q l).IsHomogeneous d)
    (hd : 0 < d) (hm : 1 ≤ m) (sq : IsPullback w q A.f t) [Smooth q] :
    GeometricallyIntegral q := by
  haveI : IsProper q := MorphismProperty.of_isPullback sq (inferInstanceAs (IsProper A.f))
  apply SmoothDomain.geometric_of_closed_fibres
  intro L _ _ b
  exact (A.fibre_dimension hj hi hQ hd hm ((IsPullback.of_hasPullback q b).paste_horiz sq)).1

end ProjectiveGraph

end
end ConjectureE.GeometricCohomology
