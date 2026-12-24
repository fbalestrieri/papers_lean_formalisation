import ConjectureE.GeometricCohomology.Restriction.AffineImmersion
import ConjectureE.GeometricCohomology.Restriction.AffineLefschetz

/-! # Smooth affine opens and the analytic Lefschetz criterion -/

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

abbrev points (p : X ⟶ Spec CField) : TopCat.{0} := TopCat.of (Pt p)

theorem affine_open [Algebra ℂ A] (i : Spec (.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ p = sp (algebraMap ℂ A)) [SmoothOfRelativeDimension m p]
    (hm : 3 ≤ m) :
    ∃ (n : ℕ) (G : Pt p → EuclideanSpace ℂ (Fin n)),
      Weak.Affine (X := points p) (support ⁻¹' Set.range i) G := by
  haveI : SmoothOfRelativeDimension m (sp (algebraMap ℂ A)) := by
    rw [← hi]
    exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension m) inferInstance i
  haveI := SmoothOfRelativeDimension.smooth m (sp (algebraMap ℂ A))
  haveI : Algebra.FiniteType ℂ A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap ℂ A))).mp inferInstance)
  obtain ⟨n,f,hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℂ) (S := A)).mp
    inferInstance
  rw [MvPolynomial.aeval_unique f] at hf
  let s := f ∘ MvPolynomial.X
  let a := point i hi
  have ha := point_embedding i hi
  let G := Function.extend a (affineMap s) 0
  have hg (x) : G (a x) = affineMap s x := ha.injective.extend_apply _ _ _
  rw [← point_image i hi]
  refine ⟨n,G,ha.isOpen_range,?_,?_⟩
  · let e := ha.isEmbedding.toHomeomorph
    have he : (Set.range a).restrict G = affineMap s ∘ e.symm := by
      funext y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [Function.comp_apply,e.symm_apply_apply]
      exact hg _
    rw [he]
    exact (affine_closed hf).comp e.symm.isClosedEmbedding
  rintro _ ⟨x,rfl⟩
  obtain ⟨D,h₀,hx,hc,hd⟩ := smooth_affine_immersion (m := m) hf x
  haveI : Nonempty (A →ₐ[ℂ] ℂ) := ⟨x⟩
  let u := IsOpenEmbedding.toOpenPartialHomeomorph a ha
  have he : G ∘ D.trans u = affineMap s ∘ D := funext fun y => hg (D y)
  refine ⟨m,hm,D.trans u,⟨h₀,?_⟩,congrArg u hx,?_⟩
  · change D 0 ∈ u.source
    rw [show u.source = Set.univ from IsOpenEmbedding.toOpenPartialHomeomorph_source ..]
    exact Set.mem_univ _
  rw [he]
  exact ⟨hc.contDiffAt,hd⟩

theorem isAffineOpen [SmoothOfRelativeDimension m p]
    (hm : 3 ≤ m) (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ (n : ℕ) (G : Pt p → EuclideanSpace ℂ (Fin n)),
      Weak.Affine (X := points p) (support ⁻¹' (U : Set X)) G := by
  obtain ⟨f,hf⟩ := sp_surjective (hU.fromSpec ≫ p)
  letI : Algebra ℂ Γ(X,U) := f.toAlgebra
  rw [← hU.range_fromSpec]
  exact affine_open (A := Γ(X,U)) hU.fromSpec hf.symm hm

end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
