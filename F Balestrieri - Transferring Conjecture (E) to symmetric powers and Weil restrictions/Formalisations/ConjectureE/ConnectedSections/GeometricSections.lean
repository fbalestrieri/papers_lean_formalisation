import ConjectureE.ConnectedSections.EmbeddedSections
import ConjectureE.SmoothDomain.SmoothIntegral

/-! # Geometric integrality of smooth projective hypersurface sections -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open ConjectureEGeometry.AuxiliaryProduct ProjectiveSpectrum MvPolynomial
namespace ConjectureE.ConnectedSections
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k L : Type} [Field k] [Field L] {n d : ℕ}

open ProjectiveSpace ConjectureEGeometry
variable {X Y S Z : Scheme.{0}} {f : MvPolynomial (Fin (n+1)) k}

def overMap (u : Y ⟶ X) (p : X ⟶ S) (t : Z ⟶ S) :
    pullback (u ≫ p) t ⟶ pullback p t :=
  pullback.lift (pullback.fst (u ≫ p) t ≫ u) (pullback.snd (u ≫ p) t)
    (by rw [Category.assoc,pullback.condition])

theorem over_square (u : Y ⟶ X) (p : X ⟶ S) (t : Z ⟶ S) :
    IsPullback (pullback.fst (u ≫ p) t) (overMap u p t) u (pullback.fst p t) := by
  have H : IsPullback (pullback.fst (u ≫ p) t) (overMap u p t ≫ pullback.snd p t)
      (u ≫ p) t := by
    rw [overMap,pullback.lift_snd]
    exact .of_hasPullback _ _
  exact H.of_bot (pullback.lift_fst ..).symm (.of_hasPullback _ _)

instance over_closed (u : Y ⟶ X) (p : X ⟶ S) (t : Z ⟶ S) [IsClosedImmersion u] :
    IsClosedImmersion (overMap u p t) :=
  MorphismProperty.of_isPullback (over_square u p t) (inferInstanceAs (IsClosedImmersion u))

theorem over_range (u : Y ⟶ X) (p : X ⟶ S) (t : Z ⟶ S) :
    Set.range (overMap u p t) = pullback.fst p t ⁻¹' Set.range u := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,congrArg (fun v => v y) (over_square u p t).w⟩
  · rintro ⟨y,h⟩
    obtain ⟨z,_,e⟩ := Scheme.exists_preimage_of_isPullback (over_square u p t) y x h
    exact ⟨z,e⟩

/-- A smooth family cut out fibrewise by positive-degree polynomials.
It suffices to check equality of the underlying closed sets. -/
theorem geometric_of_sections (p : X ⟶ S) [GeometricallyIntegral p]
    (u : Y ⟶ X) [IsClosedImmersion u] [Smooth (u ≫ p)] [QuasiCompact (u ≫ p)]
    (dim : ∀ (F : Type) [Field F] [IsAlgClosed F] (t : Spec (.of F) ⟶ S),
      2 ≤ topologicalKrullDim (pullback p t : Scheme.{0}))
    (cut : ∀ (F : Type) [Field F] [IsAlgClosed F] (t : Spec (.of F) ⟶ S),
      ∃ (m : ℕ) (i : pullback p t ⟶ Proj (projGrading F m))
        (r : ℕ) (g : MvPolynomial (Fin (m+1)) F),
        IsClosedImmersion i ∧ g.IsHomogeneous r ∧ 0 < r ∧
        pullback.fst p t ⁻¹' Set.range u = locus i g) :
    GeometricallyIntegral (u ≫ p) := by
  apply SmoothDomain.geometric_of_closed_fibres
  intro F _ _ t
  haveI := pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := p)) F t
  obtain ⟨m,i,r,g,hi,hg,hr,h⟩ := cut F t
  apply connected_of_range (overMap u p t)
  rw [over_range,h]
  exact locus_connected i (dim F t) hg hr

end
end ConjectureE.ConnectedSections
