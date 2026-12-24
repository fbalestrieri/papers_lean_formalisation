import ConjectureEGeometry.WeilRepresentable
import ConjectureEGeometry.GlobalIncidence
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Finite type of the Weil charts and fpqc descent of properness -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureEGeometry.ProjectiveWeil
open WeilAffine ZeroCycles
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K σ : Type u} [Field k] [Field K] [Algebra k K] {ι : Type u} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k K) {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)} [IsClosedImmersion i]

instance restriction_locallyOfFiniteType [LocallyOfFiniteType p] :
    LocallyOfFiniteType (structureMap b p (i := i)) := by
  apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) (chartCover b p)
  intro U
  change LocallyOfFiniteType (chartInclusion b p U ≫ structureMap b p)
  rw [chart_structure, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

private theorem separated_iff_diagonal_closed {Z T : Scheme.{u}} (r : Z ⟶ T) :
    IsSeparated r ↔ UniversallyClosed (pullback.diagonal r) := by
  constructor
  · intro _; infer_instance
  · intro _; exact ⟨IsClosedImmersion.of_isPreimmersion _ (pullback.diagonal r).isClosedMap.isClosed_range⟩

/-- Properness descends from any scalar extension. In particular an algebraic closure suffices. -/
theorem proper_of_fieldExtension (L : Type u) [Field L] [Algebra k L] {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k))
    [IsProper (extensionStructure L q)] : IsProper q := by
  let f := fieldExtensionMap (K := k) L
  let P : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  haveI : Surjective f := ⟨fun x => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  haveI : Flat f := HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hf : P f := ⟨⟨inferInstance,inferInstance⟩,inferInstanceAs (QuasiCompact (Spec.map _))⟩
  have hs : (MorphismProperty.diagonal (@UniversallyClosed : MorphismProperty Scheme.{u})) (pullback.snd q f) :=
    (separated_iff_diagonal_closed _).mp (inferInstanceAs (IsSeparated (extensionStructure L q)))
  refine { toIsSeparated := (separated_iff_diagonal_closed q).mpr ?_, toUniversallyClosed := ?_, toLocallyOfFiniteType := ?_ }
  · exact MorphismProperty.of_pullback_snd_of_descendsAlong (P := MorphismProperty.diagonal @UniversallyClosed) (Q := P) hf hs
  · exact MorphismProperty.of_pullback_snd_of_descendsAlong (P := @UniversallyClosed) (Q := P) hf (inferInstanceAs (UniversallyClosed (extensionStructure L q)))
  · exact MorphismProperty.of_pullback_snd_of_descendsAlong (P := @LocallyOfFiniteType) (Q := P) hf (inferInstanceAs (LocallyOfFiniteType (extensionStructure L q)))

end
end ConjectureEGeometry.ProjectiveWeil
