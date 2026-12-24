import ConjectureE.PowerFree.PowerFree
import ConjectureE.EtaleScheme.IntegralCovers

/-! # Reduced hypersurfaces stay reduced under étale pullback -/

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.PowerFree
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {A B : Type} [CommRing A] [CommRing B]

theorem geometric_reduced {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] :
    GeometricallyReduced f := by
  constructor
  intro K _ y Z a b h
  haveI : Smooth b := MorphismProperty.of_isPullback h ‹Smooth f›
  haveI : ∀ x : Z, IsDomain (Z.presheaf.stalk x) := EtaleScheme.stalk_over_field b
  exact isReduced_of_isReduced_stalk _

theorem reduced [IsNoetherianRing A] [_root_.IsReduced A] [Algebra A B] [Algebra.Smooth A B] :
    _root_.IsReduced B := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
  haveI : Smooth f := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  haveI := geometric_reduced f
  haveI : AlgebraicGeometry.IsReduced (Spec (.of A)) :=
    (affine_isReduced_iff _).mpr inferInstance
  exact (affine_isReduced_iff _).mp
    (GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f)

theorem radical_map [IsNoetherianRing A] [Algebra A B] [Algebra.Smooth A B]
    {I : Ideal A} (h : I.IsRadical) : (I.map (algebraMap A B)).IsRadical := by
  haveI := (Ideal.isRadical_iff_quotient_reduced I).mp h
  haveI := reduced (A := A ⧸ I) (B := (A ⧸ I) ⊗[A] B)
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
  apply (Ideal.isRadical_iff_quotient_reduced _).mpr
  refine ⟨fun x hx => e.injective ?_⟩
  rw [map_zero]
  exact _root_.IsReduced.eq_zero _ (hx.map e)

theorem Bounded.etale [IsNoetherianRing A] [IsDomain A] [IsDomain B] {m : ℕ}
    {r : A} (h : Bounded m r) (f : A →+* B) (hf : f.Etale) : Bounded m (f r) := by
  letI := f.toAlgebra
  haveI : Algebra.Etale A B := hf
  haveI := Algebra.Smooth.flat A B
  obtain ⟨d,hd,hr,he⟩ := h
  refine ⟨f d,(map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hd,?_,?_⟩
  · rw [isRadical_iff_span_singleton,← Set.image_singleton,← Ideal.map_span]
    exact radical_map (B := B) (isRadical_iff_span_singleton.mp hr)
  · rw [← map_pow]
    exact map_dvd f he
end
end ConjectureE.PowerFree
