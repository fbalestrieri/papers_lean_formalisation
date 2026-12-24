import ConjectureE.Core.GeometricCovers
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Descending finite étale covers by relative normalization -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE

/-- The descent part of the homotopy exact sequence for a smooth
proper morphism all of whose closed fibres have trivial finite covers. -/
def FibrationDescent : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L]
    (X Y : Scheme.{0}) (s : Y ⟶ Spec (.of L)) (f : X ⟶ Y),
    Smooth s → IsProper s → GeometricallyIntegral s →
    Smooth f → IsProper f → GeometricallyIntegral f →
    (∀ y : Spec (.of L) ⟶ Y, y ≫ s = 𝟙 _ → TrivialCovers (pullback f y)) →
    ∀ (T : Scheme.{0}) (a : T ⟶ X), ConnectedSpace T → IsFinite a → Etale a →
    ∃ (B : Scheme.{0}) (b : B ⟶ Y) (j : T ⟶ B),
      ConnectedSpace B ∧ IsFinite b ∧ Etale b ∧ IsPullback j a b f

end ConjectureE

namespace ConjectureE.CoverDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y T P : Scheme.{0}}

theorem integral_retraction {A B : Type} [CommRing A] [CommRing B] [IsDomain B]
    (i : A →+* B) (h : i.IsIntegral) (r : B →+* A) (hr : ∀ a, r (i a) = a) :
    Function.Bijective i := by
  letI := i.toAlgebra
  haveI := i.domain_nontrivial
  have hker (b : B) (hb : r b = 0) : b = 0 := by
    by_contra ne
    obtain ⟨a,ha,c,hc⟩ :=
      (show _root_.IsIntegral A b from h b).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ne)
    apply ha
    rw [← hr a,show i a = b * c from hc,map_mul,hb,zero_mul]
  refine ⟨(show Function.LeftInverse r i from hr).injective,fun b => ⟨r b,?_⟩⟩
  exact sub_eq_zero.mp (hker _ (by rw [map_sub,hr,sub_self]))

/-- An integral morphism from an integral scheme with a section is
an isomorphism. This will recognize the normalization after base change. -/
theorem integral_section [IsIntegral X] (f : X ⟶ Y) [IsIntegralHom f]
    (s : Y ⟶ X) (h : s ≫ f = 𝟙 _) : IsIso f := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := .isomorphisms _) (f := f)
  intro y
  obtain ⟨_,⟨U,hU,rfl⟩,hy,-⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  have e : U ≤ s ⁻¹ᵁ f ⁻¹ᵁ U := by rw [← Scheme.Hom.comp_preimage,h]; exact le_rfl
  haveI : Nonempty (f ⁻¹ᵁ U) := ⟨s y,e hy⟩
  let r := s.appLE _ _ e
  have hr : f.app U ≫ r = 𝟙 _ := by
    rw [Scheme.Hom.app_eq_appLE,show r = s.appLE _ _ e from rfl,Scheme.Hom.appLE_comp_appLE]
    simp [h]
    simp [Scheme.Hom.appLE]
    exact Y.presheaf.map_id _
  refine ⟨U,hy,(isIso_morphismRestrict_iff_isIso_app _ hU).mpr
    ((ConcreteCategory.isIso_iff_bijective _).mpr ?_)⟩
  exact integral_retraction (f.app U).hom (f.isIntegral_app U hU) r.hom
    (fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) a)

variable (f : X ⟶ Y) (a : T ⟶ X)

def graph : T ⟶ pullback (a ≫ f) f := pullback.lift (𝟙 _) a (Category.id_comp _)

theorem graph_fst : graph f a ≫ pullback.fst (a ≫ f) f = 𝟙 _ := pullback.lift_fst ..
theorem graph_snd : graph f a ≫ pullback.snd (a ≫ f) f = a := pullback.lift_snd ..

/-- A transport takes a sheet over one point to a sheet over another
point of the same fibre and restricts to the identity on the graph. -/
def Transport : Prop :=
  ∃ l : pullback (a ≫ f) f ⟶ T, l ≫ a = pullback.snd (a ≫ f) f ∧ graph f a ≫ l = 𝟙 _

variable [Smooth f] [IsProper f] [GeometricallyIntegral f] [IsFinite a]

theorem normalization_square [IsIntegral T] [IsLocallyNoetherian T] (h : Transport f a) :
    IsPullback (a ≫ f).toNormalization a (a ≫ f).fromNormalization f := by
  let g := a ≫ f
  let r := pullback.snd g f
  obtain ⟨l,hl,e⟩ := h
  let v := r.normalizationDesc l a hl.symm
  let d := graph f a ≫ r.toNormalization
  have hd : d ≫ v = 𝟙 _ := by
    rw [show d = _ ≫ _ from rfl,Category.assoc,Scheme.Hom.toNormalization_normalizationDesc,e]
  haveI := integral_section v d hd
  haveI : IsIso (d ≫ v) := by rw [hd]; infer_instance
  haveI := IsIso.of_isIso_comp_right d v
  let u := d ≫ g.normalizationPullback f
  refine IsPullback.of_iso_pullback ⟨g.toNormalization_fromNormalization⟩ (asIso u) ?_ ?_
  · change (graph f a ≫ r.toNormalization) ≫ g.normalizationPullback f ≫ pullback.fst _ _ = _
    rw [Category.assoc, Scheme.Hom.toNormalization_normalizationPullback_fst,
      ← Category.assoc,graph_fst,Category.id_comp]
  · change (graph f a ≫ r.toNormalization) ≫ g.normalizationPullback f ≫ pullback.snd _ _ = _
    rw [g.normalizationPullback_snd,Category.assoc,Scheme.Hom.toNormalization_fromNormalization,
      graph_snd]

theorem descend [IsIntegral T] [IsLocallyNoetherian T] [Etale a] (h : Transport f a) :
    ∃ (B : Scheme.{0}) (b : B ⟶ Y) (j : T ⟶ B),
      ConnectedSpace B ∧ IsFinite b ∧ Etale b ∧ IsPullback j a b f := by
  have sq := normalization_square f a h
  have et : Etale (a ≫ f).fromNormalization :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip
      ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩ (inferInstanceAs (Etale a))
  exact ⟨_,_,_,inferInstance,(IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨inferInstance,inferInstance⟩,et,sq⟩

end
end ConjectureE.CoverDescent
