import ConjectureE.GeometricCohomology.SmoothPencil

/-! # Density of the graph away from the exceptional divisor -/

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

variable {g : MvPolynomial (Fin (n+1)) k}

variable {i : D ⟶ X}

/-- A closed subscheme smooth of strictly smaller dimension in a
smooth equidimensional scheme has empty interior. -/
theorem smaller_closed [Infinite k] (p : X ⟶ Spec (.of k)) {l : Y ⟶ X}
    [IsClosedImmersion l] [hp : SmoothOfRelativeDimension (m+1) p]
    [SmoothOfRelativeDimension m (l ≫ p)] : Dense (Set.range l)ᶜ := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  by_contra hn
  let V : X.Opens := ⟨U,hU⟩
  haveI : Nonempty (V : Scheme.{0}) := hne.to_subtype
  have h (x : (V : Scheme.{0})) : V.ι x ∈ Set.range l := by
    by_contra hx
    exact hn ⟨_,x.property,hx⟩
  choose t ht using h
  haveI : Nonempty Y := Nonempty.map t inferInstance
  have hi : Topology.IsInducing t := by
    rw [← l.isClosedEmbedding.isInducing.of_comp_iff]
    rw [show (⇑l) ∘ t = V.ι from funext ht]
    exact V.ι.isOpenEmbedding.isInducing
  have hl := IsInducing.topologicalKrullDim_le hi
  haveI := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (m+1)) hp V.ι
  rw [field_dimension (n := m+1) (V.ι ≫ p),field_dimension (n := m) (l ≫ p)] at hl
  exact (Nat.not_succ_le_self m) (by exact_mod_cast hl)

variable [Infinite k] [IsClosedImmersion i] [IsAffineHom j]
    [hp : SmoothOfRelativeDimension (m+r+1) p]
    [hs : SmoothOfRelativeDimension m (i ≫ p)]

include hp hs in
theorem Ratios.graph_dense [Mono u]
    (H : Ratios u j g F) (hj : j ≫ projectiveStructure k n = p)
    (hi : ZeroScheme i j p (Fin.cons g F))
    (hg : g.IsHomogeneous d) (hF : ∀ l, (F l).IsHomogeneous d) (hd : 0 < d) :
    Dense {z : Z | ambient u z ∉ locus j g} := by
  obtain ⟨b,sq,hb⟩ := H.exceptional hi
  haveI : IsClosedImmersion b :=
    MorphismProperty.of_isPullback sq.flip (inferInstanceAs (IsClosedImmersion i))
  haveI := parameter_dimension k r
  haveI : SmoothOfRelativeDimension (m+r+1) (projection u ≫ ground (Fin r) k) := by
    rw [show m+r+1 = m+1+r by omega]
    exact H.smooth_total (m := m) hj hi hg hF hd
  haveI : SmoothOfRelativeDimension m (exceptionalProjection r i p) :=
    dimension_on_pullback (IsPullback.of_hasPullback (i ≫ p) (ground (Fin r) k)) hs
  haveI : SmoothOfRelativeDimension (m+r) (b ≫ projection u ≫ ground (Fin r) k) := by
    rw [← Category.assoc,hb]
    exact smoothOfRelativeDimension_comp m r _ _
  apply (smaller_closed (m := m+r) (l := b) (projection u ≫ ground (Fin r) k)).mono
  intro z hz h
  obtain ⟨t,ht⟩ := (H.exceptional_range hj hi hg hd).mpr h
  obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback sq z t ht.symm
  exact hz ⟨w,hw⟩

end
end ConjectureE.GeometricCohomology
