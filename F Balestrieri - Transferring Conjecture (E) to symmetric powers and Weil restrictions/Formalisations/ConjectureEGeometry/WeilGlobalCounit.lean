import ConjectureEGeometry.WeilAffineCounit
import ConjectureEGeometry.WeilProjective
import ConjectureEGeometry.ZeroCycles
import Mathlib.AlgebraicGeometry.Cover.Directed

/-! # Evaluation over the global projective Weil restriction charts

The universal affine evaluations agree over every open inclusion. Gluing on
the scalar extension of the chart cover produces a single morphism over K.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureEGeometry.ProjectiveWeil
open WeilAffine SymmetricPowerCharts ZeroCycles
open ProjectiveQuotient (sections restriction)
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K σ : Type u} [Field k] [Field K] [Algebra k K] {ι : Type u} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k K) {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)} [IsClosedImmersion i]

def structureMap : gluedScheme b p (i := i) ⟶ Spec (.of k) := by
  refine colimit.desc (diagram b p (i := i)) ⟨_, ⟨fun U => scalarMap (k := k) (affineRing b (sections p U)), ?_⟩⟩
  intro U V f
  change chartMap b p _ ≫ _ = _ ≫ 𝟙 _
  rw [Category.comp_id]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (restrictionMap b (restriction p (leOfHom f))).comp_algebraMap)

@[reassoc] theorem chart_structure (U : ProjectiveChart i) :
    chartInclusion b p U ≫ structureMap b p = scalarMap (k := k) (affineRing b (sections p U)) := colimit.ι_desc _ _

instance : Category (chartCover b p (i := i)).I₀ := inferInstanceAs (Category (ProjectiveChart i))

instance coverDirected : (chartCover b p (i := i)).LocallyDirected where
  trans f := (diagram b p).map f
  trans_id := (diagram b p).map_id
  trans_comp := (diagram b p).map_comp
  w := colimit.w (diagram b p)
  directed {U V} t := by
    let f := chartInclusion b p U
    let g := chartInclusion b p V
    have eq : f (pullback.fst f g t) = g (pullback.snd f g t) :=
      congrArg (fun m : pullback f g ⟶ gluedScheme b p => m t) pullback.condition
    obtain ⟨L, h, h', s, hs, _⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram b p)).mp eq
    refine ⟨L, h, h', s, ?_⟩
    apply (pullback.fst f g).isOpenEmbedding.injective
    exact (congrArg (fun m : chartObj b p L ⟶ chartObj b p U => m s) (pullback.lift_fst _ _ _)).trans hs
  property_trans f := inferInstanceAs (IsOpenImmersion ((diagram b p).map f))

abbrev extendedCover : (scalarExtension K (structureMap b p (i := i))).OpenCover := (chartCover b p (i := i)).pullback₁ (extensionProjection K (structureMap b p))

/-- The extension of a Weil chart, viewed as an open of the extended glued scheme. -/
def chartTest (U : ProjectiveChart i) : (extendedCover b p).X U ⟶
    pullback (scalarMap (k := k) (affineRing b (sections p U))) (scalarMap (k := k) K) := by
  let r := structureMap b p (i := i)
  let v := extensionProjection K r
  refine pullback.lift (pullback.snd v (chartInclusion b p U)) (pullback.fst v _ ≫ extensionStructure K r) ?_
  erw [← chart_structure, ← Category.assoc, ← (pullback.condition (f := v) (g := chartInclusion b p U)), Category.assoc, Category.assoc]
  exact congrArg (pullback.fst v (chartInclusion b p U) ≫ ·) pullback.condition

@[reassoc] theorem chartTest_natural {U V : ProjectiveChart i} (h : U ⟶ V) :
    (extendedCover b p).trans h ≫ chartTest b p V = chartTest b p U ≫ changeTest (K := K) (restrictionMap b (restriction p (leOfHom h))) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, chartTest, changeTest, pullback.lift_fst, pullback.lift_fst_assoc]
    exact pullback.lift_snd _ _ _
  · simp only [Category.assoc, chartTest, changeTest, pullback.lift_snd]
    rw [← Category.assoc]
    exact congrArg (· ≫ extensionStructure K _) ((pullback.lift_fst _ _ _).trans (Category.comp_id _))

abbrev evaluateChart (U : ProjectiveChart i) : (extendedCover b p).X U ⟶ X :=
  chartTest b p U ≫ schemeEvaluation b (sections p U) ≫ (chart_affine U).fromSpec

theorem evaluateChart_natural {U V : ProjectiveChart i} (h : U ⟶ V) :
    (extendedCover b p).trans h ≫ evaluateChart b p V = evaluateChart b p U := by
  dsimp only [evaluateChart]
  rw [chartTest_natural_assoc, evaluation_natural_assoc]
  congr 1
  congr 1
  exact (chart_affine V).map_fromSpec (chart_affine U) _

/-- Global evaluation morphism on the scalar extension of the glued scheme. -/
def evaluation : scalarExtension K (structureMap b p (i := i)) ⟶ X :=
  (extendedCover b p).glueMorphismsOfLocallyDirected (evaluateChart b p) (evaluateChart_natural b p)

@[reassoc] theorem chart_evaluation (U : ProjectiveChart i) :
    (extendedCover b p).f U ≫ evaluation b p = evaluateChart b p U :=
  (extendedCover b p).map_glueMorphismsOfLocallyDirected _ _ U

@[reassoc] theorem fromSpec_over (U : ProjectiveChart i) :
    (chart_affine U).fromSpec ≫ p = scalarMap (k := K) (sections p U) := by
  change _ = Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop ≫ X.presheaf.map _)
  rw [Spec.map_comp, Spec.map_comp, ← (chart_affine U).fromSpec_toSpecΓ]
  simp only [Category.assoc, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

@[reassoc] theorem evaluation_over : evaluation b p (i := i) ≫ p = extensionStructure K (structureMap b p) := by
  apply (extendedCover b p).hom_ext
  intro U
  rw [chart_evaluation_assoc]
  rw [fromSpec_over, schemeEvaluation_over]
  exact pullback.lift_snd _ _ _

end
end ConjectureEGeometry.ProjectiveWeil
