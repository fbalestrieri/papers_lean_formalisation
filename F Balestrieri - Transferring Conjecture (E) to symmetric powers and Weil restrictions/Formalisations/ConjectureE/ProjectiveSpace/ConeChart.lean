import ConjectureE.ProjectiveSpace.NormalizedCoordinates

/-! # Evaluation of projective basic-open sections on the affine cone

For a closed embedding, regular functions on the restriction of D₊(h)
are homogeneous fractions of degree zero. Their image on the cone is
well-defined modulo the homogeneous ideal of the embedded space.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open ConjectureEGeometry.AuxiliaryProduct
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k R : Type} [Field k] [CommRing R] {X : Scheme.{0}} {n : ℕ}
    (j : X ⟶ Proj (projGrading k n)) [IsClosedImmersion j]
local notation "G" => projGrading k n

structure Patch (k : Type) [Field k] (n : ℕ) where
  h : MvPolynomial (Fin (n+1)) k
  u : ℕ
  positive : 0 < u
  hom : h.IsHomogeneous u

namespace Patch
variable (B : Patch k n)

abbrev patch := Proj.basicOpen G B.h
abbrev domain := j ⁻¹ᵁ B.patch

theorem affine : IsAffineOpen B.patch := Proj.isAffineOpen_basicOpen G _ B.hom B.positive
theorem affine_domain : IsAffineOpen (B.domain j) := B.affine.preimage j

abbrev inc := (B.affine_domain j).fromSpec

variable {B}

variable (B)

/-- A projective principal open of positive degree around the point
inside any specified open neighbourhood. -/
theorem refine_open {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ B : Patch k n, x ∈ Set.range (B.inc j) ∧ Set.range (B.inc j) ⊆ U := by
  obtain ⟨O,hO,rfl⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp hU
  obtain ⟨_,⟨f,rfl⟩,mem,sub⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens G).isOpen_iff.mp hO (j x) hx
  change j x ∈ Proj.basicOpen G f at mem
  change (Proj.basicOpen G f : Set (Proj G)) ⊆ O at sub
  rw [Proj.basicOpen_eq_iSup_proj] at mem sub
  obtain ⟨d,hd⟩ := TopologicalSpace.Opens.mem_iSup.mp mem
  have hh : GradedRing.proj G d f ∈ G d := ((DirectSum.decompose G f) d).property
  have cover : j x ∈ ⨆ i : Fin (n+1), Proj.basicOpen G (MvPolynomial.X i) := by
    rw [standard_open_cover]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp cover
  let C : Patch k n := ⟨_,d+1,Nat.succ_pos _,(show (GradedRing.proj G d f).IsHomogeneous d
    from hh).mul (MvPolynomial.isHomogeneous_X k i)⟩
  refine ⟨C,?_⟩
  rw [inc,IsAffineOpen.range_fromSpec]
  have eq : C.patch = Proj.basicOpen G (GradedRing.proj G d f) ⊓
      Proj.basicOpen G (MvPolynomial.X i) := Proj.basicOpen_mul ..
  rw [domain,eq]
  exact ⟨⟨hd,hi⟩,fun y hy => sub (TopologicalSpace.Opens.mem_iSup.mpr ⟨d,hy.1⟩)⟩

end Patch
end
end ConjectureE.ProjectiveSpace
