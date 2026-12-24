import ConjectureE.GeometricCohomology.Jets.ComplexTopology

/-! # Affine evaluation charts over a specified complex structure -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
namespace Analytification
variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

abbrev Pt (p : X ⟶ Spec CField) := PointsAt p (RingHom.id ℂ)

abbrev morphism {p : X ⟶ Spec CField} (x : Pt p) : Spec CField ⟶ X := x.val

theorem pt_over {p : X ⟶ Spec CField} (x : Pt p) :
    morphism x ≫ p = sp (algebraMap ℂ ℂ) := x.property

abbrev support {p : X ⟶ Spec CField} (x : Pt p) : X :=
  morphism x (IsLocalRing.closedPoint ℂ)

theorem continuous_support (p : X ⟶ Spec CField) : Continuous (support (p := p)) := by
  have he : support (p := p) = (ComplexPoints.carrier ∘ Subtype.val) := by
    funext x
    exact congrArg (morphism x) (Subsingleton.elim _ _)
  rw [he]
  exact continuous_carrier.comp continuous_subtype_val

theorem embedding_over (i : Y ⟶ X) [IsOpenImmersion i] (p : X ⟶ Spec CField) :
    IsOpenEmbedding (pointsAtMap i p (RingHom.id ℂ)) := by
  have h := open_embedding i
  refine ⟨IsEmbedding.of_comp (pointsAtMap i p (RingHom.id ℂ)).continuous
    continuous_subtype_val (h.isEmbedding.comp IsEmbedding.subtypeVal),?_⟩
  have he : Set.range (pointsAtMap i p (RingHom.id ℂ)) =
      Subtype.val ⁻¹' Set.range (ComplexPoints.map i) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,rfl⟩
    · rintro ⟨y,hy⟩
      refine ⟨⟨y,?_⟩,Subtype.ext hy⟩
      change (show Spec CField ⟶ Y from y) ≫ i ≫ p = _
      rw [← Category.assoc]
      exact (congrArg (fun z : Spec CField ⟶ X => z ≫ p) hy).trans x.property
  rw [he]
  exact h.isOpen_range.preimage continuous_subtype_val

variable [Algebra ℂ A]

/-- Pointwise convergence of complex characters. -/
scoped instance characterTopology : TopologicalSpace (A →ₐ[ℂ] ℂ) :=
  .induced (fun x : A →ₐ[ℂ] ℂ => (⇑x : A → ℂ)) inferInstance

theorem eval_continuous (a : A) : Continuous (fun x : A →ₐ[ℂ] ℂ => x a) :=
  (continuous_apply a).comp continuous_induced_dom

theorem continuous_character {E : Type} [TopologicalSpace E] {f : E → A →ₐ[ℂ] ℂ} :
    Continuous f ↔ ∀ a, Continuous (fun x => f x a) :=
  continuous_induced_rng.trans continuous_pi_iff

abbrev character (x : A →ₐ[ℂ] ℂ) : AffinePoints (.of A) := CommRingCat.ofHom x.toRingHom

theorem character_embedding : IsEmbedding (character (A := A)) := by
  refine ⟨⟨?_⟩,fun x y h => DFunLike.ext x y (fun a =>
    congrArg (fun v : AffinePoints (.of A) => evaluator v a) h)⟩
  rw [characterTopology]
  exact (induced_compose (f := character) (g := evaluator)).symm

variable {p : X ⟶ Spec CField} (i : Spec (.of A) ⟶ X)
    (hi : i ≫ p = sp (algebraMap ℂ A))

def point (x : A →ₐ[ℂ] ℂ) : Pt p :=
  ⟨sp x.toRingHom ≫ i,by
    change (sp x.toRingHom ≫ i) ≫ p = _
    rw [Category.assoc,hi,sp_comp]
    exact congrArg sp x.comp_algebraMap⟩

theorem point_continuous : Continuous (point i hi) :=
  ((continuous_chart i).comp (character_embedding (A := A)).continuous).subtype_mk _

theorem point_range :
    Set.range (point i hi) = Subtype.val ⁻¹' Set.range (ComplexPoints.map i) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨sp y.toRingHom,rfl⟩
  · rintro ⟨z,hz⟩
    obtain ⟨e,he⟩ := sp_surjective (show Spec CField ⟶ Spec (.of A) from z)
    have h : sp e ≫ i = morphism x := by rw [he]; exact hz
    have hc : e.comp (algebraMap ℂ A) = algebraMap ℂ ℂ := by
      apply sp_inj
      rw [← sp_comp,← hi,← Category.assoc,h,pt_over]
    exact ⟨⟨e,DFunLike.congr_fun hc⟩,Subtype.ext h⟩

theorem point_embedding [IsOpenImmersion i] : IsOpenEmbedding (point i hi) := by
  have H := open_embedding i
  refine ⟨IsEmbedding.of_comp (point_continuous i hi) continuous_subtype_val
    (H.isEmbedding.comp ((affineHomeomorph (.of A)).symm.isEmbedding.comp character_embedding)),?_⟩
  rw [point_range]
  exact H.isOpen_range.preimage continuous_subtype_val

theorem point_image [IsOpenImmersion i] :
    Set.range (point i hi) = support (p := p) ⁻¹' Set.range i := by
  rw [point_range]
  ext x
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨(show Spec CField ⟶ Spec (.of A) from z) (IsLocalRing.closedPoint ℂ),
      congrArg (fun t : Spec CField ⟶ X => t (IsLocalRing.closedPoint ℂ)) hz⟩
  · intro hx
    have H : Set.range (morphism x) ⊆ Set.range i := by
      rintro _ ⟨y,rfl⟩
      rw [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
      exact hx
    exact ⟨IsOpenImmersion.lift i (morphism x) H,IsOpenImmersion.lift_fac ..⟩

theorem point_morphism [IsOpenImmersion i] (x : Pt p) (h : support x ∈ Set.range i) :
    ∃ e : A →ₐ[ℂ] ℂ, point i hi e = x := by
  change x ∈ Set.range (point i hi)
  rw [point_image]
  exact h

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
