import ConjectureE.ConnectedSections.ProjectiveConnectedness
import ConjectureE.ProjectiveSpace.NormalizedCoordinates

/-! # Connected hypersurface sections of an embedded scheme -/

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

local notation "G" => projGrading k n

def atOrigin (k : Type) [Field k] (n : ℕ) : MvPolynomial (Fin (n+1)) k →ₐ[k] k :=
  { constantCoeff with commutes' := fun a => constantCoeff_C _ a }

theorem kernel_origin : RingHom.ker (atOrigin k n) = vertex G := by
  ext f
  change constantCoeff f = (0 : k) ↔ f ∈ HomogeneousIdeal.irrelevant G
  rw [HomogeneousIdeal.mem_irrelevant_iff,GradedRing.proj_apply,constantCoeff_eq]
  change coeff 0 f = 0 ↔ (decomposition.decompose' f 0 : MvPolynomial (Fin (n+1)) k) = 0
  rw [decomposition.decompose'_apply,homogeneousComponent_zero,← map_zero (C (σ := Fin (n+1)) (R := k)),
    C_inj]

theorem constants_units (a : MvPolynomial (Fin (n+1)) k) (ha : a ∈ G 0) :
    a = 0 ∨ IsUnit a := by
  rw [projGrading,homogeneousSubmodule_zero,Submodule.mem_one] at ha
  obtain ⟨r,rfl⟩ := ha
  rcases eq_or_ne r 0 with rfl | hr
  · exact Or.inl (map_zero _)
  · exact Or.inr ((isUnit_iff_ne_zero.mpr hr).map _)

variable {X Y S : Scheme.{0}} {f : MvPolynomial (Fin (n+1)) k}

/-- The underlying closed subset of a hypersurface section. -/
def locus (j : X ⟶ Proj G) (f : MvPolynomial (Fin (n+1)) k) : Set X :=
  j ⁻¹' zeroLocus G {f}

theorem mem_locus (j : X ⟶ Proj G) (x : X) :
    x ∈ locus j f ↔ j x ∉ Proj.basicOpen G f := by
  change j x ∈ zeroLocus G {f} ↔ (j x : ProjectiveSpectrum G) ∉ basicOpen G f
  rw [mem_zeroLocus,Set.singleton_subset_iff,mem_basicOpen,not_not]
  rfl

theorem locus_connected [IrreducibleSpace X] (j : X ⟶ Proj G) [IsClosedImmersion j]
    (dim : 2 ≤ topologicalKrullDim X) (hf : f.IsHomogeneous d) (hd : 0 < d) :
    _root_.IsConnected (locus j f) := by
  let g : X → ProjectiveSpectrum G := j
  have H : IsClosedEmbedding g := j.isClosedEmbedding
  have ir : IsIrreducible (Set.range g) := by
    rw [← Set.image_univ]
    exact ((irreducibleSpace_def _).mp inferInstance).image _ H.continuous.continuousOn
  have hdim := dim.trans (IsInducing.topologicalKrullDim_le
    (H.isInducing.codRestrict (Set.mem_range_self (f := g))))
  have h : _root_.IsConnected (g '' locus j f) := by
    change _root_.IsConnected (g '' g ⁻¹' zeroLocus G {f})
    rw [Set.image_preimage_eq_inter_range,Set.inter_comm]
    exact section_connected (atOrigin k n) kernel_origin constants_units H.isClosed_range
      ir hdim (n := d) hf hd
  exact ⟨Set.image_nonempty.mp h.1,H.isInducing.isPreconnected_image.mp h.2⟩

theorem connected_of_range (u : Y ⟶ X) [IsClosedImmersion u]
    (h : _root_.IsConnected (Set.range u)) : ConnectedSpace Y := by
  rw [connectedSpace_iff_univ]
  rw [← Set.image_univ] at h
  exact ⟨Set.image_nonempty.mp h.1,u.isClosedEmbedding.isInducing.isPreconnected_image.mp h.2⟩

end
end ConjectureE.ConnectedSections
