import ConjectureE.GeometricCohomology.Jets.EtaleCovering

/-! # Étale local homeomorphisms on the full small site of a smooth complex scheme -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface

namespace Comparison

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open SmoothDimension

theorem local_chart {A : Type} [CommRing A] [Algebra ℂ A]
    (f : Y ⟶ X) [Etale f] (p : X ⟶ Spec CField)
    (i : Spec (.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ p = sp (algebraMap ℂ A))
    (ha : (algebraMap ℂ A).IsStandardSmoothOfRelativeDimension m) :
    IsLocalHomeomorphOn (pointsAtMap f p (RingHom.id ℂ))
      (support ⁻¹' (f ⁻¹' Set.range i)) := by
  intro y hy
  obtain ⟨x,hx⟩ : f (support y) ∈ Set.range i := hy
  obtain ⟨z,hz,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := i) (support y) x hx.symm
  obtain ⟨B,j,hj,b,hb⟩ := (pullback f i).exists_Spec_apply_eq z
  let a := j ≫ pullback.fst f i
  let c := j ≫ pullback.snd f i
  obtain ⟨g,hg⟩ := sp_surjective c
  letI : Algebra ℂ B := (g.comp (algebraMap ℂ A)).toAlgebra
  let e : A →ₐ[ℂ] B := ⟨g,fun _ => rfl⟩
  have he : sp e.toRingHom = c := hg
  have hE : e.toRingHom.Etale := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)
      (φ := CommRingCat.ofHom e.toRingHom)).mp
    change Etale (sp e.toRingHom)
    rw [he]
    infer_instance
  have hw : a ≫ f = sp e.toRingHom ≫ i := by
    rw [he,show a = _ from rfl,show c = _ from rfl,Category.assoc,Category.assoc,
      pullback.condition]
  have hA : a ≫ f ≫ p = sp (algebraMap ℂ B) := by
    rw [← Category.assoc,hw,Category.assoc,hi,sp_comp]
    rfl
  have hF : pointsAtMap f p (RingHom.id ℂ) ∘ point a hA = point i hi ∘ Covering.restriction e := by
    funext t
    apply Subtype.ext
    change (sp t.toRingHom ≫ a) ≫ f = sp (t.toRingHom.comp e.toRingHom) ≫ i
    rw [Category.assoc,hw,← Category.assoc,sp_comp]
  have he' : IsLocalHomeomorph (pointsAtMap f p (RingHom.id ℂ) ∘ point a hA) := by
    rw [hF]
    exact (point_embedding i hi).isLocalHomeomorph.comp (Covering.etale_local e hE ha)
  have he'' := he'.isLocalHomeomorphOn (s := Set.univ) |>.of_comp_right
    (point_embedding a hA).isLocalHomeomorph.isLocalHomeomorphOn
  rw [Set.image_univ,point_image] at he''
  exact he'' y ⟨b,by change pullback.fst f i (j b) = _; rw [hb,hz]⟩

theorem etale_local (f : Y ⟶ X) [Etale f] (p : X ⟶ Spec CField) [Smooth p] :
    IsLocalHomeomorph (pointsAtMap f p (RingHom.id ℂ)) := by
  intro x
  obtain ⟨V,u,m,hu,⟨z,hz⟩,hm⟩ := local_dimension p (f (support x))
  obtain ⟨A,i,c,hi,⟨a,ha⟩,hc,hc'⟩ := standard_chart (n := m) (u ≫ p) z
  letI : Algebra ℂ A := c.toAlgebra
  have he : (i ≫ u) ≫ p = sp (algebraMap ℂ A) := (Category.assoc ..).trans hc
  exact local_chart f p (i ≫ u) he (m := m) hc' x
    ⟨a,by rw [Scheme.Hom.comp_apply,ha,hz]⟩

end Comparison

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
