import ConjectureE.GeometricCohomology.AffineDimension

/-! # Dimensions of components meeting a smooth locus -/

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

/-- Nonempty opens in an integral scheme locally of finite type
over a field have the same dimension as the ambient scheme. -/
theorem open_dimension (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsIntegral X]
    (a : Y ⟶ X) [IsOpenImmersion a] [Nonempty Y] :
    topologicalKrullDim Y = topologicalKrullDim X := by
  haveI := LocallyOfFiniteType.jacobsonSpace p
  haveI := isIntegral_of_isOpenImmersion a
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := nonempty_inter_closedPoints (Set.range_nonempty a)
    a.isOpenEmbedding.isOpen_range.isLocallyClosed
  have h : y ∈ closedPoints Y :=
    preimage_closedPoints_subset a.isOpenEmbedding.injective a.continuous hy
  rw [← closedPoint_coheight p (a y) hy,← closedPoint_coheight (a ≫ p) y h,
    coheight_eq_of_isOpenImmersion]

theorem component_upper [Infinite k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (T : irreducibleComponents X) {x : X} (hx : x ∈ T.val) (hd : DimAt m p x) :
    topologicalKrullDim T.val ≤ ↑m := by
  obtain ⟨V,l,hl,⟨z,hz⟩,hs⟩ := hd
  let a := pullback.fst (componentι T) l
  let b := pullback.snd (componentι T) l
  obtain ⟨s,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := componentι T) (g := l)
    ⟨x,hx⟩ z hz.symm
  haveI : Nonempty (pullback (componentι T) l : Scheme.{0}) := ⟨s⟩
  haveI : Nonempty V := ⟨z⟩
  change topologicalKrullDim (componentScheme T) ≤ _
  rw [← open_dimension (componentι T ≫ p) a,← field_dimension (n := m) (l ≫ p)]
  exact IsInducing.topologicalKrullDim_le b.isClosedEmbedding.isInducing

attribute [local instance] specializationOrder in
theorem dimension_le_components (d : WithBot ℕ∞)
    (h : ∀ T : irreducibleComponents X, topologicalKrullDim T.val ≤ d) :
    topologicalKrullDim X ≤ d := by
  rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_iSup_height]
  apply iSup_le
  intro x
  let T : irreducibleComponents X :=
    ⟨irreducibleComponent x,irreducibleComponent_mem_irreducibleComponents x⟩
  let z : componentScheme T := ⟨x,mem_irreducibleComponent⟩
  change (Order.height (componentι T z) : WithBot ℕ∞) ≤ d
  rw [closed_height]
  refine (Order.height_le_krullDim z).trans ?_
  rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := componentScheme T))]
  exact h T

end
end ConjectureE.GeometricCohomology
