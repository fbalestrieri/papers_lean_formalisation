import ConjectureE.GeometricCohomology.ComponentMeet
import ConjectureE.GeometricCohomology.OpenDimension
import ConjectureE.GeometricCohomology.PartialIntersections

/-! # Purity and connectedness of intersections with a common smooth section -/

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

open ConjectureEGeometry.PrincipalBaseChange ConjectureEGeometry.CorrespondenceCycles
open TopologicalSpace
variable {r : ℕ} {u : Y ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k} {g : MvPolynomial (Fin (n+1)) k}
    {D : Scheme.{0}} {b : D ⟶ Y}

/-- The expected local dimension along a positive-degree section,
together with the number of equations, controls every component. -/
theorem ZeroScheme.pure [Infinite k] [IsIntegral X]
    [IsClosedImmersion u] [IsClosedImmersion j] [IsClosedImmersion b]
    [SmoothOfRelativeDimension (m+r) p] [NoetherianSpace Y]
    (H : ZeroScheme u j p F) (hj : j ≫ projectiveStructure k n = p)
    (hb : Cut b (u ≫ j) (u ≫ p) g) (hg : g.IsHomogeneous d) (hd : 0 < d)
    (hm : 2 ≤ m) (hs : ∀ t, DimAt m (u ≫ p) (b t))
    (T : irreducibleComponents Y) :
    topologicalKrullDim T.val = ↑m ∧ (T.val ∩ Set.range b).Nonempty := by
  have he := H.component_meets hj hb hg hd hm T
  haveI := SmoothOfRelativeDimension.smooth (m+r) p
  refine ⟨le_antisymm ?_ (H.component_lower T),he⟩
  obtain ⟨_,hx,t,rfl⟩ := he
  exact component_upper (u ≫ p) T hx (hs t)

/-- The section need not be a smooth member of a flag. Smoothness of
the common scheme and the equation count give the required local
dimension on the larger intersection. -/
theorem ZeroScheme.pure_connected [Infinite k] [IsIntegral X] [IsProper p]
    [IsClosedImmersion u] [IsClosedImmersion j] [IsClosedImmersion b]
    [hp : SmoothOfRelativeDimension (m+1+r) p] [ConnectedSpace D]
    [hs : SmoothOfRelativeDimension m (b ≫ u ≫ p)]
    (H : ZeroScheme u j p F) (hj : j ≫ projectiveStructure k n = p)
    (hb : Cut b (u ≫ j) (u ≫ p) g) (hg : g.IsHomogeneous d)
    (hF : ∀ t, (F t).IsHomogeneous d) (hd : 0 < d) (hm : 1 ≤ m) :
    ConnectedSpace Y ∧ topologicalKrullDim Y = ↑(m+1) ∧
      ∀ T : irreducibleComponents Y,
        topologicalKrullDim T.val = ↑(m+1) ∧ (T.val ∩ Set.range b).Nonempty := by
  haveI : IsNoetherian Y :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (u ≫ p)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (u ≫ p) }
  haveI : NoetherianSpace Y := IsNoetherian.noetherianSpace
  haveI : SmoothOfRelativeDimension m ((b ≫ u) ≫ p) := by rwa [Category.assoc]
  haveI : SmoothOfRelativeDimension (m+r+1) p := by
    rw [show m+r+1 = m+1+r by omega]
    exact hp
  have h (t) : DimAt (m+1) (u ≫ p) (b t) :=
    (H.step hb).along H hF (z := t) rfl ((dimAt_iff _).mp inferInstance _)
  have hc := H.pure hj hb hg hd (m := m+1) (by omega) h
  haveI := H.connected hj hb hg hd (m := m+1) (by omega)
  refine ⟨inferInstance,le_antisymm (dimension_le_components _ fun T => (hc T).1.le) ?_,hc⟩
  obtain ⟨t⟩ := (inferInstance : Nonempty D)
  obtain ⟨V,l,hl,⟨z,_⟩,hs⟩ := h t
  haveI : Nonempty V := ⟨z⟩
  rw [← field_dimension (n := m+1) (l ≫ u ≫ p)]
  exact IsInducing.topologicalKrullDim_le l.isOpenEmbedding.isInducing

end
end ConjectureE.GeometricCohomology
