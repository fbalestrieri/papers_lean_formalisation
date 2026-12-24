import ConjectureE.GeometricCohomology.Restriction.AnalyticPoints
import ConjectureE.GeometricCohomology.Jets.PathConnected
import ConjectureE.GeometricCohomology.Restriction.AffineRestriction

/-! # Weak Lefschetz for smooth hypersurface sections -/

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
variable {j : X ⟶ Proj (projGrading ℂ n)}
    {i : Y ⟶ X} {F : MvPolynomial (Fin (n+1)) ℂ}

theorem cut_complement (hj : j ≫ projectiveStructure ℂ n = p) (hi : i ≫ p = q)
    (hd : 0 < d) (hf : F.IsHomogeneous d) (h : Cut i j p F) :
    (Set.range (overMap i hi))ᶜ = support (p := p) ⁻¹'
      ((j ⁻¹ᵁ Proj.basicOpen (projGrading ℂ n) F : X.Opens) : Set X) := by
  ext x
  rw [overMap_range]
  let b := algebraMap ℂ ℂ
  let z := IsLocalRing.closedPoint ℂ
  obtain ⟨v,l,hl,he⟩ := Jet.coordinates (morphism x) j b (by rw [hj]; exact pt_over x)
  have hc := (h ℂ (morphism x) b b v l hl (pt_over x) he).factors
  change ¬ Factors i (morphism x) ↔ z ∈ (morphism x ≫ j) ⁻¹ᵁ Proj.basicOpen _ F
  rw [he,affinePoint_homogeneous b v l hl hd hf,PrimeSpectrum.mem_basicOpen,
    Ideal.eq_bot_of_prime z.asIdeal,Ideal.mem_bot,hc]

theorem cut_restriction [IsClosedImmersion j] [IsClosedImmersion i]
    [SmoothOfRelativeDimension (m+1) p] [SmoothOfRelativeDimension m q]
    (hj : j ≫ projectiveStructure ℂ n = p) (hi : i ≫ p = q)
    (hm : 2 ≤ m) (hd : 0 < d) (hf : F.IsHomogeneous d) (h : Cut i j p F) :
    Weak.Restriction (overHom i hi) := by
  haveI := compact j hj
  haveI := hausdorff j hj
  haveI := Connected.smooth_contractible p (m+1)
  haveI := Connected.smooth_contractible q m
  have ha := (Proj.isAffineOpen_basicOpen (projGrading ℂ n) F hf hd).preimage j
  obtain ⟨N,G,hG⟩ := isAffineOpen (p := p) (m := m+1) (by omega) _ ha
  have hc : Weak.Affine (X := points p) (Set.range (overMap i hi))ᶜ G := by
    rw [cut_complement hj hi hd hf h]
    exact hG
  exact hc.restriction (i := overHom i hi) (closed_embedding_over i hi).isEmbedding

end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
