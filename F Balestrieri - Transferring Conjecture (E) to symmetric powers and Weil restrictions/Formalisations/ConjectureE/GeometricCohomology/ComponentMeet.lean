import ConjectureE.GeometricCohomology.ComponentBound

/-! # Every geometric component meets a common positive-degree section -/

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

theorem meets_section [IsClosedImmersion j] (T : irreducibleComponents X)
    (ht : 2 ≤ topologicalKrullDim T.val) (hg : g.IsHomogeneous d) (hd : 0 < d) :
    (T.val ∩ locus j g).Nonempty := by
  obtain ⟨x,hx⟩ := (locus_connected (componentι T ≫ j) ht hg hd).1
  exact ⟨x.val,x.property,hx⟩

theorem connected_by_section {S : Set Y} (hs : _root_.IsConnected S)
    (h : ∀ T : irreducibleComponents Y, (T.val ∩ S).Nonempty) : ConnectedSpace Y := by
  obtain ⟨x,hx⟩ := hs.1
  rw [connectedSpace_iff_univ]
  refine ⟨⟨x,Set.mem_univ _⟩,isPreconnected_of_forall x ?_⟩
  intro y _
  let T : irreducibleComponents Y := ⟨irreducibleComponent y,irreducibleComponent_mem_irreducibleComponents y⟩
  exact ⟨T.val ∪ S,Set.subset_univ _,Or.inr hx,Or.inl mem_irreducibleComponent,
    IsPreconnected.union' (h T) T.property.1.isConnected.2 hs.2⟩

theorem ZeroScheme.component_meets [Infinite k] [IsIntegral X]
    [IsClosedImmersion u] [IsClosedImmersion j] [IsClosedImmersion b]
    [SmoothOfRelativeDimension (m+r) p] [NoetherianSpace Y]
    (H : ZeroScheme u j p F) (hj : j ≫ projectiveStructure k n = p)
    (hb : Cut b (u ≫ j) (u ≫ p) g) (hg : g.IsHomogeneous d) (hd : 0 < d)
    (hm : 2 ≤ m) (T : irreducibleComponents Y) :
    (T.val ∩ Set.range b).Nonempty := by
  rw [hb.range (by rw [Category.assoc,hj]) hg hd]
  exact meets_section T ((show (2 : WithBot ℕ∞) ≤ ↑m by exact_mod_cast hm).trans
    (H.component_lower (m := m) T)) hg hd

theorem ZeroScheme.connected [Infinite k] [IsIntegral X]
    [IsClosedImmersion u] [IsClosedImmersion j] [IsClosedImmersion b]
    [SmoothOfRelativeDimension (m+r) p] [NoetherianSpace Y] [ConnectedSpace D]
    (H : ZeroScheme u j p F) (hj : j ≫ projectiveStructure k n = p)
    (hb : Cut b (u ≫ j) (u ≫ p) g) (hg : g.IsHomogeneous d) (hd : 0 < d)
    (hm : 2 ≤ m) : ConnectedSpace Y :=
  connected_by_section (isConnected_range b.continuous) (H.component_meets hj hb hg hd hm)

end
end ConjectureE.GeometricCohomology
