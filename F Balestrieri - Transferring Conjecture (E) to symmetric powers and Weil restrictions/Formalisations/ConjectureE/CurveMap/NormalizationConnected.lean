import ConjectureE.CurveMap.FiniteBirational
import ConjectureE.CurveMap.PositiveNormalization
import ConjectureE.EtaleScheme.IntegralCovers

/-! # Connectedness from the relative normalization -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ChowFiniteOrder
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {X Y Z T : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]

theorem preconnected_of_integral_closure (A B : Type) [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain (integralClosure A B)] : PreconnectedSpace (PrimeSpectrum B) := by
  apply preconnectedSpace_iff_clopen.mpr
  intro s hs
  obtain ⟨e,⟨he,rfl⟩,-⟩ := PrimeSpectrum.existsUnique_idempotent_basicOpen_eq_of_isClopen hs
  let d : integralClosure A B := ⟨e,EtaleFibre.integral_idempotent he⟩
  have hd : d * (d - 1) = 0 := by
    rw [mul_sub,mul_one,show d*d=d from Subtype.ext he,sub_self]
  rcases mul_eq_zero.mp hd with h|h
  · rw [show e = 0 from congrArg Subtype.val h,PrimeSpectrum.basicOpen_zero]
    exact .inl rfl
  · rw [show e = 1 from congrArg Subtype.val (sub_eq_zero.mp h),PrimeSpectrum.basicOpen_one]
    exact .inr rfl

theorem preconnected_of_normalization [Nonempty X] [IsIntegral Y]
    (f : X ⟶ Y) [Flat f] [IsAffineHom f] [IsIntegral f.normalization] :
    PreconnectedSpace X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show f x ∈ (⊤ : Y.Opens) from trivial)
  let W := f ⁻¹ᵁ U
  haveI : Nonempty (f.fromNormalization ⁻¹ᵁ U) := by
    refine ⟨f.toNormalization x,show f.fromNormalization (f.toNormalization x) ∈ U from ?_⟩
    rwa [← Scheme.Hom.comp_apply,Scheme.Hom.toNormalization_fromNormalization]
  letI := (f.app U).hom.toAlgebra
  haveI : IsDomain (integralClosure Γ(Y,U) Γ(X,W)) := Function.Injective.isDomain
    (f.normalizationObjIso hu).inv.hom (ConcreteCategory.bijective_of_isIso _).injective
  haveI : PreconnectedSpace (Spec Γ(X,W)) := preconnected_of_integral_closure Γ(Y,U) Γ(X,W)
  haveI : PreconnectedSpace W.toScheme := (hu.preimage f).isoSpec.inv.surjective.denseRange.preconnectedSpace
    (hu.preimage f).isoSpec.inv.continuous
  have hd : DenseRange W.ι := by
    intro z
    obtain ⟨t,ht,he⟩ := Flat.generalizingMap f
      (show genericPoint Y ⤳ f z from (genericPoint_spec Y).specializes trivial)
    apply closure_mono _ (specializes_iff_mem_closure.mp ht)
    rw [Set.singleton_subset_iff,Scheme.Opens.range_ι]
    change f t ∈ U
    rw [he]
    exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr ⟨_,trivial,hx⟩
  exact hd.preconnectedSpace W.ι.continuous

theorem smooth_integral_of_connected {k : Type} [Field k]
    (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [ConnectedSpace X] :
    IsIntegral X := by
  haveI : ∀ x : X, IsDomain (X.presheaf.stalk x) := EtaleScheme.stalk_over_field p
  haveI : IsNoetherian X := (AlgebraicGeometry.isNoetherian_iff _).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian p,QuasiCompact.compactSpace_of_compactSpace p⟩
  exact (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr
    ⟨SmoothDomain.irreducible_of_stalks,isReduced_of_isReduced_stalk _⟩

theorem normalization_change (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [IsIso f.fromNormalization] (g : Z ⟶ Y) [Smooth g] :
    IsIso (pullback.snd f g).fromNormalization := by
  rw [← Scheme.Hom.normalizationPullback_snd]
  infer_instance

theorem nonempty_pair [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⟶ Y) (g : Z ⟶ Y) [IsDominant f] [IsDominant g] :
    Nonempty ↥(pullback f g) := by
  obtain ⟨w,-⟩ := Scheme.Pullback.exists_preimage_pullback (genericPoint X) (genericPoint Z)
    ((generic_image f).trans (generic_image g).symm)
  exact ⟨w⟩

theorem integral_pair {k : Type} [Field k] [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⟶ Y) [IsAffineHom f] [Smooth f] [IsDominant f] [IsIso f.fromNormalization]
    (g : Z ⟶ Y) [Smooth g] [IsDominant g]
    (p : Z ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] : IsIntegral (pullback f g) := by
  haveI : IsAffineHom (pullback.snd f g) := MorphismProperty.of_isPullback
    (.of_hasPullback _ _) ‹IsAffineHom f›
  haveI := normalization_change f g
  haveI : IsIntegral (pullback.snd f g).normalization :=
    IsIntegral.of_isIso (inv (pullback.snd f g).fromNormalization)
  haveI := nonempty_pair f g
  haveI := preconnected_of_normalization (pullback.snd f g)
  haveI : ConnectedSpace ↥(pullback f g) := ⟨inferInstance⟩
  exact smooth_integral_of_connected (pullback.snd f g ≫ p)

theorem normalization_of_section {k : Type} [Field k] [CharZero k]
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [LocallyOfFiniteType f] [IsDominant f] (p : Y ⟶ Spec (.of k)) [Smooth p]
    (s : Spec Y.functionField ⟶ X) (hs : s ≫ f = genericMorphism Y) : IsIso f.fromNormalization := by
  haveI := finite_type_normalization f p
  haveI : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  haveI := IsDominant.of_comp f.toNormalization f.fromNormalization
  apply iso_of_generic_section f.fromNormalization (normal_smooth p) (s ≫ f.toNormalization)
  rw [Category.assoc,Scheme.Hom.toNormalization_fromNormalization,hs]

end
end ConjectureE.CurveMap
