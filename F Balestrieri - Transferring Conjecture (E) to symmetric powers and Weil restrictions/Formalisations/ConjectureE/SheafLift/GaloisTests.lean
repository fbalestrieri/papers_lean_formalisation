import ConjectureE.SheafLift.LineConstants
import ConjectureEGeometry.ArithmeticAmbientLift

/-! # The finite Galois torsors of a smooth variety -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X Y : Scheme.{0}}

theorem integral_chart (p : X ⟶ space k) [Smooth p] (x : X) :
    ∃ (B : CommRingCat.{0}) (_ : IsDomain B) (j : Spec B ⟶ X),
      IsOpenImmersion j ∧ x ∈ Set.range j := by
  obtain ⟨A,i,_,y,rfl⟩ := Scheme.exists_Spec_apply_eq x
  let S := Spec A
  obtain ⟨W,hw,_,_⟩ := EtaleScheme.integral_neighbourhood (i ≫ p)
    (Ω := S.residueField y) (S.fromSpecResidueField y)
  obtain ⟨w,ew⟩ := hw (show y ∈ Set.range (S.fromSpecResidueField y) from
    ⟨IsLocalRing.closedPoint _,Scheme.fromSpecResidueField_apply _ _⟩)
  obtain ⟨B,g,_,z,rfl⟩ := Scheme.exists_Spec_apply_eq w
  haveI : Nonempty (Spec B) := ⟨z⟩
  have hd := (affine_isIntegral_iff B).mp (isIntegral_of_isOpenImmersion g)
  exact ⟨B,hd,g ≫ W.ι ≫ i,inferInstance,z,congrArg i ew⟩

attribute [local instance] field_etale
variable [FiniteDimensional k K] [IsGalois k K] (p : X ⟶ space k)

theorem base_etale (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K] :
    Etale (extensionProjection K p) := by
  haveI : Etale (fieldExtensionMap (K := k) K) := etale_spec k K
  exact inferInstanceAs (Etale (pullback.fst p (fieldExtensionMap K)))

abbrev baseTest (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K] :
    X.Etale := MorphismProperty.Over.mk ⊤ (extensionProjection K p) (base_etale p K)

abbrev structureArrow (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K] :
    baseTest p K ⟶ Brauer.topTest X :=
  MorphismProperty.Over.homMk (extensionProjection K p) (Category.comp_id _)

abbrev conjugate (g : Gal(K/k)) : baseTest p K ⟶ baseTest p K :=
  MorphismProperty.Over.homMk (scalarAutomorphism p g) (scalarAutomorphism_projection p g)

theorem conjugate_snd (g : Gal(K/k)) : (conjugate p g).left ≫ extensionStructure K p =
    extensionStructure K p ≫ spec g.toAlgHom.toRingHom := pullback.lift_snd ..

theorem conjugate_id : conjugate p (1 : Gal(K/k)) = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · exact (scalarAutomorphism_projection p 1).trans (Category.id_comp _).symm
  · change (conjugate p (1 : Gal(K/k))).left ≫ extensionStructure K p =
      𝟙 _ ≫ extensionStructure K p
    rw [conjugate_snd,Category.id_comp]
    exact (congrArg (extensionStructure K p ≫ ·) (Spec.map_id (.of K))).trans (Category.comp_id _)

theorem conjugate_mul (g h : Gal(K/k)) :
    conjugate p (g*h) = conjugate p g ≫ conjugate p h := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · exact (MorphismProperty.Over.w _).trans (MorphismProperty.Over.w _).symm
  · change (conjugate p (g*h)).left ≫ extensionStructure K p =
      ((conjugate p g).left ≫ (conjugate p h).left) ≫ extensionStructure K p
    rw [conjugate_snd,Category.assoc,conjugate_snd,← Category.assoc,conjugate_snd,Category.assoc,
      spec_comp]
    rfl

omit [FiniteDimensional k K] in
theorem normal_maps {D : Type} [CommRing D] [IsDomain D] (a b : space D ⟶ space K)
    (e : a ≫ fieldExtensionMap (K := k) K = b ≫ fieldExtensionMap K) :
    ∃ g : Gal(K/k), a ≫ spec g.toAlgHom.toRingHom = b := by
  let l := (Spec.preimage a).hom
  let m := (Spec.preimage b).hom
  have ha : spec l = a := Spec.map_preimage _
  have hb : spec m = b := Spec.map_preimage _
  have he : l.comp (algebraMap k K) = m.comp (algebraMap k K) := by
    have H : spec (l.comp (algebraMap k K)) = spec (m.comp (algebraMap k K)) := by
      rw [← spec_comp,← spec_comp,ha,hb]
      exact e
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective H)
  letI : Algebra k D := (l.comp (algebraMap k K)).toAlgebra
  let x : K →ₐ[k] D := ⟨l,fun _ => rfl⟩
  let y : K →ₐ[k] D := ⟨m,DFunLike.congr_fun he.symm⟩
  let f := IsScalarTower.toAlgHom k D (FractionRing D)
  obtain ⟨g,hg⟩ := normal_embeddings (f.comp x) (f.comp y)
  refine ⟨g,?_⟩
  rw [← ha,← hb,spec_comp]
  exact congrArg spec (RingHom.ext fun t => IsFractionRing.injective D (FractionRing D) (hg t))

omit [FiniteDimensional k K] [IsGalois k K] in
theorem field_map_free [Nonempty Y] (a : Y ⟶ space K) (g h : Gal(K/k))
    (e : a ≫ spec g.toAlgHom.toRingHom = a ≫ spec h.toAlgHom.toRingHom) : g = h := by
  let y : Y := Classical.choice inferInstance
  let b := Y.fromSpecResidueField y
  let l := (Spec.preimage (b ≫ a)).hom
  have he : spec l = b ≫ a := Spec.map_preimage _
  have H : spec (l.comp g.toAlgHom.toRingHom) = spec (l.comp h.toAlgHom.toRingHom) := by
    rw [← spec_comp,← spec_comp,he,Category.assoc,Category.assoc,e]
  have eq := congrArg CommRingCat.Hom.hom (Spec.map_injective H)
  exact AlgEquiv.ext fun t => l.injective (DFunLike.congr_fun eq t)

theorem base_torsor [Smooth p] (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] : Torsor (structureArrow p K) (conjugate p) := by
  haveI : Surjective (fieldExtensionMap (K := k) K) := ⟨fun _ =>
    ⟨IsLocalRing.closedPoint K,Subsingleton.elim _ _⟩⟩
  refine ⟨inferInstanceAs (Surjective (pullback.fst p (fieldExtensionMap K))),
    conjugate_id p,conjugate_mul p,fun g => (Brauer.terminalTest _).hom_ext _ _,?_,?_⟩
  · intro V ne a g h e
    apply field_map_free (a.left ≫ extensionStructure K p)
    rw [Category.assoc,Category.assoc,← conjugate_snd,← conjugate_snd,← Category.assoc,
      ← Category.assoc]
    exact congrArg (fun m => m.left ≫ extensionStructure K p) e
  intro V a b _ x
  haveI : Etale V.hom := V.prop
  obtain ⟨D,_,i,_,z,hz⟩ := integral_chart (V.hom ≫ p) x
  let W := MorphismProperty.Over.mk ⊤ (i ≫ V.hom) (inferInstance : Etale (i ≫ V.hom))
  let j : W ⟶ V := MorphismProperty.Over.homMk i rfl
  have e (u : V ⟶ baseTest p K) :
      (i ≫ u.left ≫ extensionStructure K p) ≫ fieldExtensionMap K = i ≫ V.hom ≫ p := by
    rw [Category.assoc,Category.assoc,show extensionStructure K p ≫ fieldExtensionMap K =
      extensionProjection K p ≫ p from pullback.condition.symm]
    change i ≫ u.left ≫ (baseTest p K).hom ≫ p = _
    rw [← Category.assoc u.left,MorphismProperty.Over.w]
  obtain ⟨g,hg⟩ := normal_maps _ _ ((e a).trans (e b).symm)
  refine ⟨W,j,z,hz,g,?_⟩
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · exact (MorphismProperty.Over.w (j ≫ a ≫ conjugate p g)).trans (MorphismProperty.Over.w (j ≫ b)).symm
  · change (i ≫ a.left ≫ (conjugate p g).left) ≫ extensionStructure K p =
      (i ≫ b.left) ≫ extensionStructure K p
    rw [Category.assoc,Category.assoc,conjugate_snd,Category.assoc]
    simpa only [Category.assoc] using hg

end
end ConjectureE.SheafLift
