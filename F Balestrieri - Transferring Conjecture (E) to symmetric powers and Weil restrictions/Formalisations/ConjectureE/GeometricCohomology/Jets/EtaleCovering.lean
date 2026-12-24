import ConjectureE.GeometricCohomology.Jets.AffineCovering

/-! # Finite étale morphisms give analytic covering maps -/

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

namespace Covering
open CategoryTheory.Limits
variable [Algebra ℂ A] [Algebra ℂ B] {m : ℕ}

open SmoothDimension

theorem transfer {U V E F : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace E] [TopologicalSpace F]
    {i : U → E} {j : V → F} (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    {f : E → F} {g : U → V} (hg : IsCoveringMap g)
    (h : ∀ x, f (i x) = j (g x)) (he : f ⁻¹' Set.range j = Set.range i) :
    IsCoveringMapOn f (Set.range j) := by
  refine IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hj.isOpen_range
    (by rw [he]; exact hi.isOpen_range) ?_
  let a := hi.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr he.symm)
  let b := hj.isEmbedding.toHomeomorph
  have H : (Set.range j).restrictPreimage f = b ∘ g ∘ a.symm := by
    funext x
    obtain ⟨y,rfl⟩ := a.surjective x
    rw [Function.comp_apply,Function.comp_apply,a.symm_apply_apply]
    exact Subtype.ext (h y)
  rw [H]
  exact (hg.comp_homeomorph a.symm).homeomorph_comp b

variable (f : Y ⟶ X) (p : X ⟶ Spec CField)

theorem at_chart [IsFinite f] [Etale f] (i : Spec (.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ p = sp (algebraMap ℂ A))
    (ha : (algebraMap ℂ A).IsStandardSmoothOfRelativeDimension m) :
    IsCoveringMapOn (pointsAtMap f p (RingHom.id ℂ)) (Set.range (point i hi)) := by
  let W := pullback f i
  let j := W.isoSpec.inv ≫ pullback.fst f i
  let b := W.isoSpec.inv ≫ pullback.snd f i
  obtain ⟨g,hg⟩ := sp_surjective b
  letI : Algebra ℂ Γ(W, ⊤) := (g.comp (algebraMap ℂ A)).toAlgebra
  let e : A →ₐ[ℂ] Γ(W, ⊤) := ⟨g,fun _ => rfl⟩
  have he : sp e.toRingHom = b := hg
  have hf : e.toRingHom.Finite := by
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom e.toRingHom)).mp
    change IsFinite (sp e.toRingHom)
    rw [he]
    infer_instance
  have hE : e.toRingHom.Etale := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)
      (φ := CommRingCat.ofHom e.toRingHom)).mp
    change Etale (sp e.toRingHom)
    rw [he]
    infer_instance
  have hw : j ≫ f = sp e.toRingHom ≫ i := by
    rw [he,show j = _ from rfl,show b = _ from rfl,Category.assoc,Category.assoc,
      pullback.condition]
  have hj : j ≫ f ≫ p = sp (algebraMap ℂ Γ(W, ⊤)) := by
    rw [← Category.assoc,hw,Category.assoc,hi,sp_comp]
    rfl
  refine transfer (point_embedding j hj) (point_embedding i hi)
    (finite_etale_cover e hf hE ha) ?_ ?_
  · intro x
    apply Subtype.ext
    change (sp x.toRingHom ≫ j) ≫ f = sp (x.toRingHom.comp e.toRingHom) ≫ i
    rw [Category.assoc,hw,← Category.assoc,sp_comp]
  · rw [point_image,point_image]
    have hr : Set.range ⇑j = Set.range ⇑(pullback.fst f i) := by
      change Set.range (⇑(pullback.fst f i) ∘ ⇑W.isoSpec.inv) = _
      rw [Set.range_comp,Set.range_eq_univ.mpr W.isoSpec.inv.surjective,Set.image_univ]
    rw [hr,Scheme.Pullback.range_fst]
    rfl

/-- Finite étale covers of smooth complex schemes induce covering maps on
complex points, including on smooth nonproper open subschemes. -/
theorem finite_etale [IsFinite f] [Etale f] [Smooth p] :
    IsCoveringMap (pointsAtMap f p (RingHom.id ℂ)) := by
  intro x
  obtain ⟨V,u,m,hu,⟨z,hz⟩,hm⟩ := local_dimension p (support x)
  obtain ⟨A,i,c,hi,⟨a,ha⟩,hc,hc'⟩ := standard_chart (n := m) (u ≫ p) z
  letI : Algebra ℂ A := c.toAlgebra
  have he : (i ≫ u) ≫ p = sp (algebraMap ℂ A) := (Category.assoc ..).trans hc
  refine at_chart f p (i ≫ u) he (m := m) hc' x ?_
  rw [point_image]
  exact ⟨a,by rw [Scheme.Hom.comp_apply,ha,hz]⟩

end Covering

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
