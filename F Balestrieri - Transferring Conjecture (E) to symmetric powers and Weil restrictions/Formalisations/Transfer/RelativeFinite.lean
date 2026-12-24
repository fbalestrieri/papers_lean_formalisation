import Transfer.RelativeProduct

/-! # Finiteness and flatness of the relative norm

Split the coefficients over an algebraic closure, where the morphism
is a finite product over the extended base. Descend flatness, finite
type and universal closedness along the faithfully flat extension.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveWeil
open WeilAffine ZeroCycles WeilEvaluation
open scoped TensorProduct
noncomputable section

namespace ConjectureE.Transfer.Weil.Relative

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {Z D Y T S U : Scheme.{0}}

abbrev fpqc : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact

theorem flat_descends : MorphismProperty.DescendsAlong (@Flat : MorphismProperty Scheme.{0}) fpqc := by
  apply HasRingHomProperty.descendsAlong_flat
  refine RingHom.CodescendsAlong.mk _ RingHom.Flat.respectsIso ?_
  intro R S A _ _ _ _ _ hf h
  haveI := RingHom.faithfullyFlat_algebraMap_iff.mp hf
  haveI := RingHom.flat_algebraMap_iff.mp h
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_flat_tensorProduct R A S)

attribute [local instance] flat_descends

theorem scalar_fpqc (Ω : Type) [Field Ω] [Algebra k Ω] :
    fpqc (scalarMap (k := k) Ω) := by
  have hs : Surjective (scalarMap (k := k) Ω) :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint Ω,Subsingleton.elim _ _⟩⟩
  have hf : Flat (scalarMap (k := k) Ω) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  exact ⟨⟨hs,hf⟩,inferInstanceAs (QuasiCompact (Spec.map _))⟩

theorem finite_flat_descent {g : Z ⟶ D} [IsAffineHom g] {a : S ⟶ D} (ha : fpqc a)
    {x : Y ⟶ Z} {r : Y ⟶ S} (sq : IsPullback x r g a) (hf : IsFinite r) (ht : Flat r) :
    IsFinite g ∧ Flat g := by
  have hp := IsFinite.iff_isProper_and_isAffineHom.mp hf
  have hu : UniversallyClosed g :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed) (Q := fpqc)
      sq.flip ha hp.1.toUniversallyClosed
  have hft : LocallyOfFiniteType g :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFiniteType) (Q := fpqc)
      sq.flip ha hp.1.toLocallyOfFiniteType
  exact ⟨IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨{ toIsSeparated := inferInstance, toUniversallyClosed := hu, toLocallyOfFiniteType := hft },
      inferInstance⟩,
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Flat) (Q := fpqc) sq.flip ha ht⟩

variable [CharZero k] [Module.Finite k K] [IsAffine D]
    {d : D ⟶ Spec (.of k)} {f : Z ⟶ scalarExtension K d} (M : Model d f)

theorem finite_flat [IsFinite f] [Flat f] : IsFinite M.r ∧ Flat M.r := by
  let Ω := AlgebraicClosure k
  let J := ZeroCycles.Localization.Factor k Ω K
  let e : Ω ⊗[k] K ≃ₐ[Ω] (J → Ω) := splitting
  let a := extensionProjection Ω d
  let t := extensionStructure Ω d
  have ha : a ≫ d = t ≫ scalarMap (k := k) Ω := pullback.condition
  have hq : fpqc a := MorphismProperty.pullback_fst d _ (scalar_fpqc Ω)
  let α := (Fintype.equivFin J).symm
  obtain ⟨x,hx,_⟩ := product_square e M t a ha α
  apply finite_flat_descent hq hx
  · exact total_property _ _ (@IsFinite) inferInstance
  exact total_property _ _ (@Flat) inferInstance

end ConjectureE.Transfer.Weil.Relative
