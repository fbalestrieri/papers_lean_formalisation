import ConjectureE.Adic.AdicBaseChange

/-! # Change of algebraic closure on geometric cohomology -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Adic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 320000
set_option maxRecDepth 3500

variable {k Ω E : Type} [Field k] [Field Ω] [Field E] [Algebra k Ω] [Algebra k E]
    (e : Ω ≃ₐ[k] E) {X Y : Scheme.{0}} (p : Y ⟶ Spec (.of k)) (i : X ⟶ Y)

def fieldIso : Spec (.of E) ≅ Spec (.of Ω) where
  hom := Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp,← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => e.apply_symm_apply x))
  inv_hom_id := by
    rw [← Spec.map_comp,← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => e.symm_apply_apply x))

theorem closureSquare : IsPullback (extensionProjection E p)
    (extensionStructure E p ≫ (fieldIso e).hom) p (fieldExtensionMap Ω) := by
  have H : IsPullback (fieldExtensionMap (K := k) E) (fieldIso e).hom (𝟙 _)
      (fieldExtensionMap Ω) := by
    refine IsPullback.of_vert_isIso ⟨?_⟩
    rw [Category.comp_id]
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext e.toAlgHom.comp_algebraMap.symm)
  have he := (IsPullback.of_hasPullback p (fieldExtensionMap E)).paste_vert H
  rw [Category.comp_id] at he
  exact he

def closureIso : scalarExtension E p ≅ scalarExtension Ω p := (closureSquare e p).isoPullback

@[reassoc] theorem closureIso_fst :
    (closureIso e p).hom ≫ extensionProjection Ω p = extensionProjection E p :=
  (closureSquare e p).isoPullback_hom_fst

@[reassoc] theorem closureIso_snd :
    (closureIso e p).hom ≫ extensionStructure Ω p = extensionStructure E p ≫ (fieldIso e).hom :=
  (closureSquare e p).isoPullback_hom_snd

theorem field_conjugation (σ : Gal(E/k)) :
    Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ (fieldIso e).hom =
      (fieldIso e).hom ≫ Spec.map (CommRingCat.ofHom (e.symm.autCongr σ).toRingEquiv.toRingHom) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (e.apply_symm_apply (σ (e x))).symm

theorem closure_action (σ : Gal(E/k)) :
    scalarAutomorphism p σ ≫ (closureIso e p).hom =
    (closureIso e p).hom ≫ scalarAutomorphism p (e.symm.autCongr σ) := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ extensionProjection Ω p = (_ ≫ _) ≫ extensionProjection Ω p
    rw [Category.assoc,closureIso_fst,scalarAutomorphism_projection,
      Category.assoc,scalarAutomorphism_projection,closureIso_fst]
  · change (_ ≫ _) ≫ extensionStructure Ω p = (_ ≫ _) ≫ extensionStructure Ω p
    rw [Category.assoc,closureIso_snd,← Category.assoc,scalar_structure,
      Category.assoc,field_conjugation,Category.assoc,scalar_structure,
      closureIso_snd_assoc]

end
end ConjectureE.Adic
