import ConjectureEGeometry.WeilChow
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Images of curves under proper correspondences

A nonconstant proper morphism out of an integral noetherian curve is finite.
Its scheme-theoretic image is an integral closed subscheme.
-/

open AlgebraicGeometry CategoryTheory Set
namespace ConjectureEGeometry.ChowCurveImage
open PrincipalOrders
noncomputable section
universe u

/-- The generic point is the only possible nonclosed point of the curve. -/
theorem closed_of_ne_generic (C : Curve.{u}) {x : C.scheme} (hx : x ≠ genericPoint C.scheme) :
    IsClosed ({x} : Set C.scheme) := by
  have proper : closure ({x} : Set C.scheme) ≠ univ := fun h =>
    hx ((show IsGenericPoint x univ from h).eq (genericPoint_spec C.scheme))
  have small := proper_irreducible_subsingleton C.dimension.le
    (isIrreducible_singleton (x := x)).closure isClosed_closure proper
  rw [← small.eq_singleton_of_mem (subset_closure (mem_singleton x))]
  exact isClosed_closure

/-- A nonconstant proper map from a curve has finite fibres, including over
nonclosed points of its target. Zariski's main theorem therefore makes it finite. -/
theorem isFinite_of_nonconstant (C : Curve.{u}) {Y : Scheme.{u}} (f : C.scheme ⟶ Y)
    [IsProper f] (hn : ¬ (range f).Subsingleton) : IsFinite f := by
  haveI : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y => by
    by_cases h : IsClosed ({y} : Set Y)
    · apply proper_closed_finite C.dimension.le (h.preimage f.continuous)
      intro eq
      apply hn
      rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩
      have allx (t : C.scheme) : f t = y :=
        show t ∈ f ⁻¹' ({y} : Set Y) from eq ▸ mem_univ t
      exact (allx x).trans (allx z).symm
    · refine (finite_singleton (genericPoint C.scheme)).subset ?_
      intro x hx
      by_contra ne
      apply h
      have closed := f.isClosedMap _ (closed_of_ne_generic C ne)
      simpa only [image_singleton, show f x = y from hx] using closed
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- The canonical map to the scheme-theoretic image of a proper map is proper
and surjective. -/
theorem proper_surjective_toImage {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] :
    IsProper f.toImage ∧ Surjective f.toImage := by
  haveI : IsProper (f.toImage ≫ f.imageι) := by simpa
  haveI : IsProper f.toImage := IsProper.of_comp f.toImage f.imageι
  exact ⟨inferInstance, surjective_of_isDominant_of_isClosed_range _ f.toImage.isClosedMap.isClosed_range⟩

/-- The scheme-theoretic image of a proper map from an integral scheme is integral. -/
theorem integral_image {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsProper f] :
    IsIntegral f.image := by
  haveI := (proper_surjective_toImage f).2
  haveI : IrreducibleSpace f.image := f.toImage.surjective.irreducibleSpace f.toImage.continuous
  haveI : IsSchemeTheoreticallyDominant f.toImage := by
    constructor
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun U : Y.affineOpens => ⟨f.imageι ⁻¹ᵁ U.val, U.property.preimage _⟩) ?_ fun U => ?_
    · exact f.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y)
    · rw [f.toImage.ker_apply, Scheme.IdealSheafData.ideal_bot]
      exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)
  haveI := IsSchemeTheoreticallyDominant.isReduced f.toImage
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- A nonconstant proper curve has an image of dimension exactly one. The
proof uses the generic point and closedness of the morphism on all other points. -/
theorem image_dimension (C : Curve.{u}) {Y : Scheme.{u}} (f : C.scheme ⟶ Y) [IsProper f]
    (hn : ¬ (range f).Subsingleton) : topologicalKrullDim f.image = 1 := by
  haveI := (proper_surjective_toImage f).1
  haveI := (proper_surjective_toImage f).2
  haveI := integral_image f
  let η := f.toImage (genericPoint C.scheme)
  have generic : IsGenericPoint η univ := by
    apply isGenericPoint_iff_specializes.mpr
    intro y
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    obtain ⟨x, rfl⟩ := f.toImage.surjective y
    exact ((genericPoint_spec C.scheme).specializes (mem_univ x)).map f.toImage.continuous
  have closed (y : f.image) (h : y ≠ η) : IsClosed ({y} : Set f.image) := by
    obtain ⟨x, rfl⟩ := f.toImage.surjective y
    have ne : x ≠ genericPoint C.scheme := fun he => h (congrArg f.toImage he)
    simpa only [image_singleton] using f.toImage.isClosedMap _ (closed_of_ne_generic C ne)
  have other : ∃ y : f.image, y ≠ η := by
    by_contra! h
    apply hn
    rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩
    have eq := congrArg f.imageι ((h (f.toImage x)).trans (h (f.toImage z)).symm)
    simpa only [← Scheme.Hom.comp_apply, f.toImage_imageι] using eq
  let total : TopologicalSpace.IrreducibleCloseds f.image :=
    ⟨univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
  apply le_antisymm
  · apply Order.krullDim_le_one_iff.mpr
    intro Z
    by_cases hz : (Z : Set f.image) = univ
    · exact Or.inr fun W _ => show (W : Set f.image) ⊆ Z from hz ▸ subset_univ _
    · left
      let z := Z.isIrreducible.genericPoint
      have gen : IsGenericPoint z (Z : Set f.image) := Z.isIrreducible.isGenericPoint_genericPoint Z.isClosed
      have ne : z ≠ η := fun h => hz (gen.def.symm.trans (h ▸ generic.def))
      have eq : (Z : Set f.image) = {z} := gen.def.symm.trans (closed z ne).closure_eq
      intro W hw
      obtain ⟨w, hw'⟩ := W.isIrreducible.nonempty
      have he : w = z := (congrArg (fun T : Set f.image => w ∈ T) eq).mp (hw hw')
      change (Z : Set f.image) ⊆ W
      rw [eq, singleton_subset_iff, ← he]
      exact hw'
  · apply Order.one_le_krullDim_iff.mpr
    obtain ⟨y, hy⟩ := other
    let Z : TopologicalSpace.IrreducibleCloseds f.image := ⟨{y}, isIrreducible_singleton, closed y hy⟩
    refine ⟨Z, total, lt_of_le_of_ne (subset_univ _) ?_⟩
    intro eq
    have hy' : η ∈ Z := eq ▸ (show η ∈ total from mem_univ _)
    exact hy (show η = y from hy').symm

/-- The nonconstant image gives an actual embedded curve and the canonical map
to this curve is finite and surjective. -/
def embeddedImage (C : Curve.{u}) {Y : Scheme.{u}} [IsNoetherian Y] (f : C.scheme ⟶ Y)
    [IsProper f] (hn : ¬ (range f).Subsingleton) : Chow.EmbeddedCurve Y := by
  haveI := integral_image f
  haveI : IsLocallyNoetherian f.image := LocallyOfFiniteType.isLocallyNoetherian f.imageι
  haveI : CompactSpace f.image := QuasiCompact.compactSpace_of_compactSpace f.imageι
  haveI : IsNoetherian f.image := ⟨⟩
  exact ⟨⟨f.image, image_dimension C f hn⟩, f.imageι⟩

theorem finite_surjective_to_curve_image (C : Curve.{u}) {Y : Scheme.{u}} (f : C.scheme ⟶ Y)
    [IsProper f] (hn : ¬ (range f).Subsingleton) : IsFinite f.toImage ∧ Surjective f.toImage := by
  haveI := isFinite_of_nonconstant C f hn
  haveI : IsFinite (f.toImage ≫ f.imageι) := by simpa
  exact ⟨IsFinite.of_comp f.toImage f.imageι, (proper_surjective_toImage f).2⟩

end
end ConjectureEGeometry.ChowCurveImage
