import ConjectureEGeometry.WeilGlobalCounit
import ConjectureEGeometry.WeilAffinePoints

/-! # The global Weil evaluation on field-valued points

For an arbitrary field F/k, Spec(K ⊗ F) has finite support. Its image in a
projective target fits in one affine chart. The affine adjunction supplies
the inverse, and passage to the intersection of two charts proves uniqueness.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureEGeometry.ProjectiveWeil
open WeilAffine SymmetricPowerCharts
open ProjectiveQuotient (sections restriction)
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K σ : Type u} [Field k] [Field K] [Algebra k K] {ι : Type u} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k K) {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)} [IsClosedImmersion i]
    {R : Type u} [CommRing R] [Algebra k R]

/-- The transformation represented by the global evaluation. -/
def family (x : SchemePoints (structureMap b p (i := i)) R) : SchemePoints p (K ⊗[k] R) :=
  ⟨tensorTest (K := K) x ≫ evaluation b p, by rw [Category.assoc, evaluation_over]; exact tensorTest_snd x⟩

def chartPoint (U : ProjectiveChart i) (f : affineRing b (sections p U) →ₐ[k] R) :
    SchemePoints (structureMap b p (i := i)) R :=
  ⟨(specPoints f).val ≫ chartInclusion b p U, by rw [Category.assoc, chart_structure]; exact (specPoints f).property⟩

def chartFamily (U : ProjectiveChart i) (g : sections p U →ₐ[K] K ⊗[k] R) : SchemePoints p (K ⊗[k] R) :=
  ⟨(specPoints g).val ≫ (chart_affine U).fromSpec, by rw [Category.assoc, fromSpec_over]; exact (specPoints g).property⟩

theorem chartFamily_injective (U : ProjectiveChart i) : Function.Injective (chartFamily p (k := k) (R := R) U) := by
  intro a c h
  apply specPoints.injective
  apply Subtype.ext
  apply (cancel_mono (chart_affine U).fromSpec).mp
  exact congrArg Subtype.val h

/-- Evaluation on a chart recovers the ring-theoretic Weil adjunction. -/
theorem family_chartPoint (U : ProjectiveChart i) (f : affineRing b (sections p U) →ₐ[k] R) :
    family b p (chartPoint b p U f) = chartFamily p U (affinePoints b _ f) := by
  let r := structureMap b p (i := i)
  let t := tensorTest (K := K) (chartPoint b p U f)
  let c := tensorTest (K := K) (specPoints f)
  let g : Spec (.of (K ⊗[k] R)) ⟶ (extendedCover b p).X U :=
    pullback.lift t (c ≫ pullback.fst _ _) (by
      dsimp only [t,c,tensorTest,ZeroCycles.extensionProjection]
      erw [pullback.lift_fst, pullback.lift_fst, Category.assoc, Category.assoc])
  have a : g ≫ (extendedCover b p).f U = t := pullback.lift_fst _ _ _
  have d : g ≫ chartTest b p U = c := by
    apply pullback.hom_ext
    · rw [Category.assoc,chartTest,pullback.lift_fst]; exact pullback.lift_snd _ _ _
    · rw [Category.assoc,chartTest,pullback.lift_snd, ← Category.assoc, show g ≫ pullback.fst _ _ = t from a]
      exact (tensorTest_snd _).trans (tensorTest_snd _).symm
  apply Subtype.ext
  change t ≫ evaluation b p = _
  rw [← a, Category.assoc, chart_evaluation]
  change g ≫ chartTest b p U ≫ schemeEvaluation b _ ≫ _ = _
  rw [← Category.assoc, d, ← Category.assoc, evaluation_tensorTest]
  rfl

/-- A family whose image is in one chart determines its algebra homomorphism. -/
def liftFamily (U : ProjectiveChart i) (x : SchemePoints p (K ⊗[k] R))
    (h : Set.range x.val ⊆ U.val) : sections p U →ₐ[K] K ⊗[k] R :=
  let m := IsOpenImmersion.lift (chart_affine U).fromSpec x.val ((chart_affine U).range_fromSpec.symm ▸ h)
  specPoints.symm ⟨m, by rw [← fromSpec_over p U, ← Category.assoc, IsOpenImmersion.lift_fac, x.property]⟩

theorem chartFamily_liftFamily (U : ProjectiveChart i) (x : SchemePoints p (K ⊗[k] R))
    (h : Set.range x.val ⊆ U.val) : chartFamily p U (liftFamily p U x h) = x := by
  apply Subtype.ext
  change (specPoints (specPoints.symm _)).val ≫ _ = _
  rw [Equiv.apply_symm_apply]
  exact IsOpenImmersion.lift_fac _ _ _

theorem chartFamily_restrict {U V : ProjectiveChart i} (h : U ≤ V) (f : sections p U →ₐ[K] K ⊗[k] R) :
    chartFamily p V (f.comp (restriction p h)) = chartFamily p U f := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (f.comp (restriction p h)).toRingHom) ≫ _ = Spec.map _ ≫ _
  erw [Spec.map_comp (CommRingCat.ofHom (restriction p h).toRingHom) (CommRingCat.ofHom f.toRingHom), Category.assoc]
  exact congrArg (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ·) ((chart_affine V).map_fromSpec (chart_affine U) _)

theorem chartPoint_restrict {U V : ProjectiveChart i} (h : U ≤ V) (f : affineRing b (sections p U) →ₐ[k] R) :
    chartPoint b p V (f.comp (restrictionMap b (restriction p h))) = chartPoint b p U f := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (f.comp (restrictionMap b (restriction p h))).toRingHom) ≫ _ = Spec.map _ ≫ _
  erw [Spec.map_comp (CommRingCat.ofHom (restrictionMap b (restriction p h)).toRingHom) (CommRingCat.ofHom f.toRingHom), Category.assoc]
  exact congrArg (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ·) (colimit.w (diagram b p) (homOfLE h))

theorem exists_chartPoint_of_range (U : ProjectiveChart i) (x : SchemePoints (structureMap b p (i := i)) R)
    (h : Set.range x.val ⊆ Set.range (chartInclusion b p U)) : ∃ f, chartPoint b p U f = x := by
  let m := IsOpenImmersion.lift (chartInclusion b p U) x.val h
  let y : SchemePoints (scalarMap (k := k) (affineRing b (sections p U))) R :=
    ⟨m, by rw [← chart_structure, ← Category.assoc, IsOpenImmersion.lift_fac, x.property]⟩
  refine ⟨specPoints.symm y, Subtype.ext ?_⟩
  change (specPoints (specPoints.symm y)).val ≫ _ = _
  rw [Equiv.apply_symm_apply]
  exact IsOpenImmersion.lift_fac _ _ _

theorem compare_chartPoints {U V : ProjectiveChart i} (f : affineRing b (sections p U) →ₐ[k] R)
    (g : affineRing b (sections p V) →ₐ[k] R)
    (heq : family b p (chartPoint b p U f) = family b p (chartPoint b p V g)) :
    chartPoint b p U f = chartPoint b p V g := by
  rw [family_chartPoint,family_chartPoint] at heq
  let z := chartFamily p U (affinePoints b _ f)
  have hz : Set.range z.val ⊆ (U ⊓ V).val := by
    rintro _ ⟨s,rfl⟩
    constructor
    · rw [← (chart_affine U).range_fromSpec]; exact ⟨_,rfl⟩
    · rw [show z = _ from heq, ← (chart_affine V).range_fromSpec]; exact ⟨_,rfl⟩
  let t := (affinePoints b _).symm (liftFamily p (U ⊓ V) z hz)
  have ht := chartFamily_liftFamily p (U ⊓ V) z hz
  have hu : t.comp (restrictionMap b (restriction p (inf_le_left (a := U) (b := V)))) = f := by
    apply (affinePoints b _).injective
    apply chartFamily_injective p U
    rw [points_restrictionMap, chartFamily_restrict, show affinePoints b _ t = _ from Equiv.apply_symm_apply ..]
    exact ht
  have hv : t.comp (restrictionMap b (restriction p (inf_le_right (a := U) (b := V)))) = g := by
    apply (affinePoints b _).injective
    apply chartFamily_injective p V
    rw [points_restrictionMap, chartFamily_restrict, show affinePoints b _ t = _ from Equiv.apply_symm_apply ..]
    exact ht.trans heq
  rw [← hu, ← hv, chartPoint_restrict, chartPoint_restrict]

variable {F : Type u} [Field F] [Algebra k F]

theorem exists_chartPoint (x : SchemePoints (structureMap b p (i := i)) F) :
    ∃ U f, chartPoint b p U f = x := by
  let s := IsLocalRing.closedPoint F
  let U := (chartCover b p).idx (x.val s)
  have h : Set.range x.val ⊆ Set.range (chartInclusion b p U) := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z s]
    exact (chartCover b p).covers _
  obtain ⟨f,hf⟩ := exists_chartPoint_of_range b p U x h
  exact ⟨U,f,hf⟩

theorem fieldFamily_bijective [Infinite K] : Function.Bijective (family b p (i := i) (R := F)) := by
  constructor
  · intro x y heq
    obtain ⟨U,f,rfl⟩ := exists_chartPoint b p x
    obtain ⟨V,g,rfl⟩ := exists_chartPoint b p y
    exact compare_chartPoints b p f g heq
  · intro x
    letI : Module.Finite k K := Module.Finite.of_basis b
    letI : IsArtinianRing (F ⊗[k] K) := isArtinian_of_tower F inferInstance
    letI : IsArtinianRing (K ⊗[k] F) := (Algebra.TensorProduct.comm k F K).toRingEquiv.isArtinianRing
    letI : Finite (Spec (CommRingCat.of (K ⊗[k] F))).carrier := inferInstanceAs (Finite (PrimeSpectrum (K ⊗[k] F)))
    obtain ⟨U,h⟩ := exists_chart_for_support (i := i) x.val (fun a => a)
    have hr : Set.range x.val ⊆ U.val := Set.range_subset_iff.mpr h
    refine ⟨chartPoint b p U ((affinePoints b _).symm (liftFamily p U x hr)), ?_⟩
    rw [family_chartPoint, Equiv.apply_symm_apply, chartFamily_liftFamily]

end
end ConjectureEGeometry.ProjectiveWeil
