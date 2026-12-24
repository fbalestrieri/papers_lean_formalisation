import ConjectureEGeometry.PrincipalBaseChangeAllCurves
import ConjectureEGeometry.PrincipalBaseChangeCompletion

/-! # Iterated localization of zero-cycles

The two possible restrictions to a field at a place above a place of the
ground field agree by composition of pullback squares. In characteristic zero,
each closed point in the geometric tensor fibre has coefficient one.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace ConjectureEGeometry.WeilEvaluation
open ZeroCycles ZeroCycles.Localization ZeroCycles.LocalizationFibre PrincipalBaseChange
noncomputable section
universe u

variable {k : Type u} [Field k] (F E : Type u) [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k))

theorem fieldExtensionMap_comp : fieldExtensionMap (K := F) E ≫ fieldExtensionMap (K := k) F =
    fieldExtensionMap (K := k) E := by
  unfold fieldExtensionMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k F E).symm

private theorem iteratedExtensionSquare : IsPullback
    (extensionProjection E (extensionStructure F p) ≫ extensionProjection F p)
    (extensionStructure E (extensionStructure F p)) p (fieldExtensionMap (K := k) E) := by
  rw [← fieldExtensionMap_comp F E]
  exact ((IsPullback.of_hasPullback (extensionStructure F p) (fieldExtensionMap (K := F) E)).flip.paste_vert
    (IsPullback.of_hasPullback p (fieldExtensionMap F)).flip).flip

/-- The categorical pullback isomorphism identifying a two-step field extension with the direct one. -/
def iteratedExtensionIso : scalarExtension E (extensionStructure F p) ≅ scalarExtension E p :=
  (iteratedExtensionSquare F E p).isoPullback

@[reassoc] theorem iteratedExtensionIso_projection : (iteratedExtensionIso F E p).hom ≫ extensionProjection E p =
    extensionProjection E (extensionStructure F p) ≫ extensionProjection F p := by
  exact (iteratedExtensionSquare F E p).isoPullback_hom_fst

@[reassoc] theorem iteratedExtensionIso_structure : (iteratedExtensionIso F E p).hom ≫ extensionStructure E p =
    extensionStructure E (extensionStructure F p) := by
  exact (iteratedExtensionSquare F E p).isoPullback_hom_snd

open Classical in
private theorem coeff_point {Y : Scheme.{u}} (x y : ClosedPoint Y) :
    FreeAbelianGroup.coeff x (point y) = if y = x then (1:ℤ) else 0 := by
  classical
  simp [point, FreeAbelianGroup.coeff, Finsupp.single_apply]

theorem coeff_pushIso {Y Z : Scheme.{u}} (e : Y ≅ Z) (x : ClosedPoint Y) (z : ZeroCycles.Cycle Y) :
    FreeAbelianGroup.coeff (imagePoint e.hom x) (pushforward e.hom z) = FreeAbelianGroup.coeff x z := by
  classical
  suffices hh : (FreeAbelianGroup.coeff (imagePoint e.hom x)).comp (pushforward e.hom) = FreeAbelianGroup.coeff x from
    DFunLike.congr_fun hh z
  apply FreeAbelianGroup.lift_ext
  intro y
  change FreeAbelianGroup.coeff _ (pushforward e.hom (point y)) = FreeAbelianGroup.coeff _ (point y)
  rw [pushforward_point, multiplicity_closedImmersion, one_smul, coeff_point, coeff_point]
  have eq : imagePoint e.hom y = imagePoint e.hom x ↔ y = x :=
    ⟨fun h => Subtype.ext (e.hom.isClosedEmbedding.injective (congrArg Subtype.val h)), congrArg _⟩
  simp only [eq]

/-- Every point of the scalar extension above a closed ground-field point is closed,
even when the new field is transcendental over the ground field. -/
theorem closed_above_closed [LocallyOfFiniteType p] (x : ClosedPoint X) (y : scalarExtension F p)
    (hy : extensionProjection F p y = x.val) : IsClosed {y} := by
  let L := X.residueField x.val
  letI : Algebra k L := (baseFieldMap p x).hom.toAlgebra
  letI : Module.Finite k L := baseFieldMap_finite p x
  letI := isClosed_singleton_iff_isClosedImmersion.mp x.property
  let i := X.fromSpecResidueField x.val
  have hi : i ≫ p = fieldExtensionMap (K := k) L := (Spec.map_preimage _).symm
  have lies := Scheme.exists_preimage_of_isPullback (tensorImmersion_isPullback (L := L) F p i hi) y
    (IsLocalRing.closedPoint L) (by rw [show i (IsLocalRing.closedPoint L) = x.val from X.fromSpecResidueField_apply _ _]; exact hy)
  obtain ⟨z,hz,-⟩ := lies
  letI : IsArtinianRing (F ⊗[k] L) := isArtinian_of_tower F inferInstance
  have closed : IsClosed ({z} : Set (PrimeSpectrum (F ⊗[k] L))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal z).mpr ((IsArtinianRing.isPrime_iff_isMaximal _).mp z.isPrime)
  have image := (tensorImmersion (L := L) F p i hi).isClosedEmbedding.isClosedMap _ closed
  rw [← hz]
  convert image using 1
  exact Set.image_singleton.symm

variable [CharZero k] [CharZero F] [LocallyOfFiniteType p]

/-- Transitivity of scalar extension for formal cycles, with the canonical isomorphism. -/
theorem localize_iterated (z : ZeroCycles.Cycle X) :
    pushforward (iteratedExtensionIso F E p).hom (localize E (extensionStructure F p) (localize F p z)) =
      localize E p z := by
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro t
  let iso := iteratedExtensionIso F E p
  let s := imagePoint iso.inv t
  have st : imagePoint iso.hom s = t := Subtype.ext (by
    change (iso.inv ≫ iso.hom) t.val = t.val
    simp)
  have underlying : extensionProjection E p t.val =
      extensionProjection F p (extensionProjection E (extensionStructure F p) s.val) := by
    conv_lhs => rw [← st]
    change (iso.hom ≫ extensionProjection E p) s.val = _
    rw [iteratedExtensionIso_projection]
    rfl
  change FreeAbelianGroup.coeff t _ = FreeAbelianGroup.coeff t _
  conv_lhs => rw [← st]
  rw [coeff_pushIso]
  by_cases hx : IsClosed {extensionProjection E p t.val}
  · let x : ClosedPoint X := ⟨_, hx⟩
    let y : ClosedPoint (scalarExtension F p) := ⟨_, closed_above_closed F p x _ underlying.symm⟩
    rw [coeff_localize E (extensionStructure F p) s y rfl, coeff_localize F p y x underlying.symm,
      coeff_localize E p t x rfl]
  · rw [coeff_localize_nonclosed E p t hx]
    by_cases hy : IsClosed {extensionProjection E (extensionStructure F p) s.val}
    · let y : ClosedPoint (scalarExtension F p) := ⟨_,hy⟩
      rw [coeff_localize E (extensionStructure F p) s y rfl]
      apply coeff_localize_nonclosed
      change ¬ IsClosed {extensionProjection F p (extensionProjection E (extensionStructure F p) s.val)}
      rw [← underlying]
      exact hx
    · exact coeff_localize_nonclosed E (extensionStructure F p) s hy _

end
end ConjectureEGeometry.WeilEvaluation
