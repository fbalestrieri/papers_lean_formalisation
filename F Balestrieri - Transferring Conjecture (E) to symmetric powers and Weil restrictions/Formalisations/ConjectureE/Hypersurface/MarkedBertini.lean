import ConjectureE.Hypersurface.UniversalSection

/-! # Bertini through finitely many closed points in characteristic zero -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension

open Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

theorem dimension_of_one_point (p : X ⟶ Spec (.of R)) [Smooth p] [IrreducibleSpace X]
    {x : X} (h : DimAt m p x) : SmoothOfRelativeDimension m p := by
  obtain ⟨d,hd⟩ := global_dimension p
  obtain ⟨V,i,hi,⟨y,_⟩,hm⟩ := h
  have H := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension d) hd i
  exact (dimension_unique _ y H hm) ▸ hd

namespace MarkedSystem
variable (B : MarkedSystem j M)

theorem member_simple (a : B.I → k) {x : X} (hx : x ∈ M) :
    ∃ C : Coordinates j x, Simple C (B.member a) := by
  obtain ⟨D,hD⟩ := B.marked x hx
  refine ⟨D,(D.mem (B.member_homogeneous a) B.hd).mp (B.member_marked a hx),?_⟩
  rw [B.member_eq,map_add,map_sum,add_comm]
  apply transverse_add hD.2
  refine Ideal.sum_mem _ (fun i _ => ?_)
  rw [map_mul]
  exact (D.z.asIdeal^2).mul_mem_left _ (B.double i x hx D)

variable [hp : SmoothOfRelativeDimension (m+1) p] (hj : j ≫ projectiveStructure k n = p)
    [IsClosedImmersion j] [IsProper p] [GeometricallyIntegral p]

include hj hp in
theorem member_dimension (a : B.I → k) (hm : 1 ≤ m) (hne : M.Nonempty)
    {u : Y ⟶ X} [IsClosedImmersion u] (hu : Cut u j p (B.member a))
    [Smooth (u ≫ p)] : SmoothOfRelativeDimension m (u ≫ p) ∧ GeometricallyIntegral (u ≫ p) := by
  haveI H := hu.integral (FibreEmbedding.of_field hj) (m := m+1) (by omega)
    (B.member_homogeneous a) B.hd
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton (u ≫ p)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨D,hD⟩ := B.member_simple a hx
  have h := hu _ D.a D.r D.r D.v D.i D.hi (D.over_base hj) D.coord
  obtain ⟨y,hy⟩ := (h.range_iff D.z).mpr hD.1
  exact ⟨dimension_of_one_point _ (equation_dimAt (D.over_base hj) h hD.2 hy),H⟩

omit [GeometricallyIntegral p] in
include hj hp in
theorem exists_member [CharZero k] :
    ∃ (a : B.I → k) (Y : Scheme.{0}) (u : Y ⟶ X),
      IsClosedImmersion u ∧ Cut u j p (B.member a) ∧ Smooth (u ≫ p) := by
  haveI : IsAffineHom (first B.I p) :=
    MorphismProperty.pullback_fst p (ground B.I k) inferInstance
  obtain ⟨Z,v,hv,H⟩ := exists_cut (first B.I p ≫ j) (second B.I p) B.form_homogeneous
  obtain ⟨a,ha⟩ := B.general_smooth (m := m) hj H
  have sq := IsPullback.of_hasPullback v (graph p a)
  have hc := H.change_parameters sq (MvPolynomial.eval a) (graph_second (p := p) a)
  rw [graph_first_assoc] at hc
  refine ⟨a,_,pullback.snd v (graph p a),inferInstance,hc,?_⟩
  exact ha (sq.paste_vert (graph_square (p := p) a))

end MarkedSystem

/-- A smooth geometrically integral hypersurface section containing
any nonempty finite set of closed points, of arbitrarily high degree. -/
theorem bertini [CharZero k] [IsClosedImmersion j] [SmoothOfRelativeDimension (m+1) p]
    [IsProper p] [GeometricallyIntegral p] (hj : j ≫ projectiveStructure k n = p)
    (hm : 1 ≤ m) (hM : M.Finite) (hc : ∀ x ∈ M, IsClosed {x}) (hne : M.Nonempty)
    (N : ℕ) :
    ∃ (d : ℕ) (F : Poly k) (Y : Scheme.{0}) (u : Y ⟶ X),
      N ≤ d ∧ 0 < d ∧ F.IsHomogeneous d ∧ IsClosedImmersion u ∧ Cut u j p F ∧
        M ⊆ Set.range u ∧ SmoothOfRelativeDimension m (u ≫ p) ∧ GeometricallyIntegral (u ≫ p) := by
  haveI : IsNoetherian X := (AlgebraicGeometry.isNoetherian_iff _).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian p,QuasiCompact.compactSpace_of_compactSpace p⟩
  obtain ⟨B,hB⟩ := marked_system (m := m) hj hM hc N
  obtain ⟨a,Y,u,hu,H,sm⟩ := B.exists_member (m := m) hj
  refine ⟨_,_,Y,u,hB,B.hd,B.member_homogeneous a,hu,H,?_,B.member_dimension hj a hm hne H⟩
  rw [H.range hj (B.member_homogeneous a) B.hd]
  exact B.member_marked a

end
end ConjectureE.Hypersurface
