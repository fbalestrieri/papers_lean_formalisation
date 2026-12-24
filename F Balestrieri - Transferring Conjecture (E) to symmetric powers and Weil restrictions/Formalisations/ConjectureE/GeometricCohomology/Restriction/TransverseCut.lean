import ConjectureE.GeometricCohomology.Restriction.LocalCoordinate

/-! # A smooth projective cut is locally a coordinate hyperplane -/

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

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
  {i : Y ⟶ X} {F : MvPolynomial (Fin (n+1)) ℂ} {ι : Type}

local notation "Idx" => Fin (n+1)
variable {hj : j ≫ projectiveStructure ℂ n = p} {l t : Fin (n+1)}

theorem cut_coordinate [hp : SmoothOfRelativeDimension (m+1) p] [IsClosedImmersion i]
    [SmoothOfRelativeDimension m (i ≫ p)] (H : Cut i j p F)
    {x : Pt p} (hx : x ∈ patch hj l) (hz : value hj l F x = 0) :
    Coordinate (arcs p) (value hj l F) x := by
  obtain ⟨R,a,c,v,hv,ha,h₁,h₂,h₃,hc⟩ := normalized_chart (m := m+1) hx
  letI : Algebra ℂ R := c.toAlgebra
  obtain ⟨e,he⟩ := point_morphism (A := R) a h₂ x h₁
  have he' : morphism x = sp e.toRingHom ≫ a := congrArg morphism he.symm
  obtain ⟨y,hy⟩ := (value_cut H hx).mp hz
  have hy' : sp e.toRingHom ≫ a = morphism y ≫ 𝟙 Y ≫ i := by
    rw [Category.id_comp,← he']
    exact congrArg morphism hy.symm
  have eq := H R a c c v l hv h₂ h₃
  have sq : IsPullback (𝟙 Y) (i ≫ p) (i ≫ p) (𝟙 (Spec CField)) := IsPullback.of_id_fst
  obtain ⟨δ,hδ⟩ := fibre_derivative (m := m) sq eq hy' h₂ hc
  have hd := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (m+1)) hp a
  rw [h₂] at hd
  refine coordinate_of_derivation (A := R) h₂ hd e he' _ δ hδ ((patch_open hj l).mem_nhds hx)
    _ (fun y hy b hb => value_chart (A := R) hy h₃ hb)

theorem transverse [SmoothOfRelativeDimension (m+1) p] [IsClosedImmersion i]
    [SmoothOfRelativeDimension m (i ≫ p)] (H : Cut i j p F) (hF : F.IsHomogeneous 1)
    {L : Twist (arcs p) ι} {b : ι → Idx} (h : Frames hj L b) :
    Cartan.Transverse L (arrow i rfl) (fun a => value hj (b a) F) := by
  refine ⟨embedded i rfl,fun a => (value_hol _ _ _).mono (h.inside a),?_,
    fun a x hx => value_cut H (h.inside a hx),
    fun a x hx hz => cut_coordinate (m := m) H (h.inside a hx) hz⟩
  intro a c x ha hc
  rw [h.coeff _ _ _ ha hc]
  simpa only [pow_one] using value_scale (h.inside _ ha) (h.inside _ hc) hF

end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
