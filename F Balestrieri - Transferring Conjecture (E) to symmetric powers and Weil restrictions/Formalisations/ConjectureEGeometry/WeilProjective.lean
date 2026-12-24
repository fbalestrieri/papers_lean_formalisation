import ConjectureEGeometry.WeilLocalization
import ConjectureEGeometry.GlobalQuotient

/-! # Gluing affine Weil restrictions of projective charts

The schemes attached to affine opens of the projective target are glued by
the determinant localizations. A point belongs to an overlap precisely when
its entire family over its residue field lands in that overlap.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureEGeometry.ProjectiveWeil
open WeilAffine SymmetricPowerCharts
open ProjectiveQuotient (sections restriction restriction_id restriction_comp)
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K σ : Type u} [Field k] [Field K] [Algebra k K] {ι : Type u} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k K) {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)}

abbrev chartObj (U : ProjectiveChart i) : Scheme.{u} := affineScheme b (sections p U)
def chartMap {U V : ProjectiveChart i} (h : U ≤ V) : chartObj b p U ⟶ chartObj b p V :=
  Spec.map (CommRingCat.ofHom (restrictionMap b (restriction p h)).toRingHom)

def diagram : ProjectiveChart i ⥤ Scheme.{u} where
  obj := chartObj b p
  map f := chartMap b p (leOfHom f)
  map_id U := by
    dsimp only [chartMap]
    rw [show leOfHom (𝟙 U) = le_refl U from rfl, restriction_id, restrictionMap_id]
    exact Spec.map_id _
  map_comp f g := by
    dsimp only [chartMap]
    rw [show leOfHom (f ≫ g) = (leOfHom f).trans (leOfHom g) from rfl,
      restriction_comp p (leOfHom f) (leOfHom g), restrictionMap_comp]
    exact Spec.map_comp (CommRingCat.ofHom (restrictionMap b (restriction p (leOfHom g))).toRingHom)
      (CommRingCat.ofHom (restrictionMap b (restriction p (leOfHom f))).toRingHom)

variable [IsClosedImmersion i]
instance chartMap_open {U V : ProjectiveChart i} (h : U ≤ V) : IsOpenImmersion (chartMap b p h) := by
  obtain ⟨a, _, loc⟩ := chart_inclusion_localizes U V h
  exact restrictionMap_open b (restriction p h) (a : sections p V) loc

instance diagram_open {U V : ProjectiveChart i} (f : U ⟶ V) :
    IsOpenImmersion ((diagram b p).map f) := chartMap_open b p (leOfHom f)

private theorem unit_iff_points {B : Type u} [CommRing B] (x : B) :
    IsUnit x ↔ ∀ z : PrimeSpectrum B, x ∉ z.asIdeal := by
  constructor
  · intro h z hm
    exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm h)
  · contrapose!
    intro h
    obtain ⟨M, hM, incl⟩ := Ideal.exists_le_maximal (Ideal.span {x}) (mt Ideal.span_singleton_eq_top.mp h)
    exact ⟨⟨M,hM.isPrime⟩, incl (Ideal.subset_span (Set.mem_singleton x))⟩

abbrev pointTensor (V : ProjectiveChart i) (x : PrimeSpectrum (affineRing b (sections p V))) :=
  K ⊗[k] x.asIdeal.ResidueField

def fibreValue (V : ProjectiveChart i) (x : PrimeSpectrum (affineRing b (sections p V))) :
    sections p V →ₐ[K] pointTensor b p V x :=
  affinePoints b (sections p V) (Algebra.algHom k _ _)

def targetPoint (V : ProjectiveChart i) (x : PrimeSpectrum (affineRing b (sections p V)))
    (y : PrimeSpectrum (pointTensor b p V x)) : X :=
  (chart_affine V).fromSpec (PrimeSpectrum.comap (fibreValue b p V x).toRingHom y)

theorem chart_range_iff {U V : ProjectiveChart i} (h : U ≤ V)
    (x : PrimeSpectrum (affineRing b (sections p V))) :
    x ∈ Set.range (chartMap b p h) ↔ ∀ y, targetPoint b p V x y ∈ U.val := by
  obtain ⟨a,ha,loc⟩ := chart_inclusion_localizes U V h
  let f := restrictionMap b (restriction p h)
  letI := f.toRingHom.toAlgebra
  letI := restrictionMap_localization b (restriction p h) (a : sections p V) loc
  have hr : Set.range (PrimeSpectrum.comap f.toRingHom) =
      (PrimeSpectrum.basicOpen (chartNorm (A := sections p V) b a) : Set (PrimeSpectrum (affineRing b (sections p V)))) :=
    PrimeSpectrum.localization_away_comap_range (affineRing b (sections p U)) _
  change x ∈ Set.range (PrimeSpectrum.comap f.toRingHom) ↔ _
  rw [hr]
  change chartNorm (A := sections p V) b a ∉ x.asIdeal ↔ _
  rw [← Ideal.algebraMap_residueField_eq_zero]
  change (Algebra.algHom k _ x.asIdeal.ResidueField (chartNorm (A := sections p V) b a)) ≠ 0 ↔ _
  rw [← isUnit_iff_ne_zero]
  change IsUnit (Algebra.algHom k _ x.asIdeal.ResidueField (chartNorm (A := sections p V) b a)) ↔ _
  rw [chartNorm_test, unit_iff_points]
  apply forall_congr'
  intro y
  rw [← ha]
  change _ ↔ PrimeSpectrum.comap _ y ∈ (chart_affine V).fromSpec ⁻¹ᵁ X.basicOpen a
  rw [(chart_affine V).fromSpec_preimage_basicOpen]
  rfl

instance diagram_locallyDirected : ((diagram b p (i := i)) ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro U V W fi fj x y eq
    let z := chartMap b p (leOfHom fi) x
    have hu := (chart_range_iff b p (leOfHom fi) z).mp ⟨x,rfl⟩
    have hv := (chart_range_iff b p (leOfHom fj) z).mp ⟨y,eq.symm⟩
    let L := U ⊓ V
    let l : L ≤ W := inf_le_left.trans (leOfHom fi)
    obtain ⟨s,hs⟩ := (chart_range_iff b p l z).mpr (fun t => ⟨hu t,hv t⟩)
    refine ⟨L,homOfLE inf_le_left,homOfLE inf_le_right,s,?_,?_⟩
    · apply (chartMap b p (leOfHom fi)).isOpenEmbedding.injective
      exact (congrArg (fun f : chartObj b p L ⟶ chartObj b p W => f s)
        ((diagram b p).map_comp (homOfLE inf_le_left) fi).symm).trans hs
    · apply (chartMap b p (leOfHom fj)).isOpenEmbedding.injective
      exact (congrArg (fun f : chartObj b p L ⟶ chartObj b p W => f s)
        ((diagram b p).map_comp (homOfLE inf_le_right) fj).symm).trans (hs.trans eq)

def gluedScheme : Scheme.{u} := colimit (diagram b p (i := i))
abbrev chartInclusion (U : ProjectiveChart i) : chartObj b p U ⟶ gluedScheme b p (i := i) :=
  colimit.ι (diagram b p) U

instance chartInclusion_open (U : ProjectiveChart i) : IsOpenImmersion (chartInclusion b p U) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (diagram b p) U))

def chartCover : (gluedScheme b p (i := i)).OpenCover := Scheme.IsLocallyDirected.openCover (diagram b p)

end
end ConjectureEGeometry.ProjectiveWeil
