import ConjectureEGeometry.GlobalQuotient
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # The global marked incidence and its two projections

The local forgetful morphisms glue to a finite morphism between the projective
chart quotients. The local evaluations of the marked coordinate glue to a
morphism to the original variety. Pullback to each chart gives the original
cartesian square, as schemes.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.ProjectiveQuotient
open AffineSymmetricPower SymmetricPowerCharts
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
  {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
  {ι : Type} [Fintype ι] [DecidableEq ι] {H G : Set (Equiv.Perm ι)}

def fixedInclusion {A : Type u} [CommRing A] [Algebra k A] (incl : H ⊆ G) :
    fixedChart k A G →ₐ[k] fixedChart k A H :=
  Subalgebra.inclusion fun _ hb s hs => hb s (incl hs)

abbrev forgetChart (incl : H ⊆ G) (U : ProjectiveChart i) : chartObj p H U ⟶ chartObj p G U :=
  Spec.map (CommRingCat.ofHom (fixedInclusion (k := k) (A := sections p U) incl).toRingHom)

def forgetTransform (incl : H ⊆ G) : diagram p H (i := i) ⟶ diagram p G where
  app U := forgetChart p incl U
  naturality {U V} f := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl

abbrev forgetGlobal (incl : H ⊆ G) : globalQuotient p H (i := i) ⟶ globalQuotient p G (i := i) :=
  colimMap (forgetTransform p incl)

@[reassoc] theorem chart_forgetGlobal (incl : H ⊆ G) (U : ProjectiveChart i) :
    chartInclusion p H U ≫ forgetGlobal p incl = forgetChart p incl U ≫ chartInclusion p G U :=
  ι_colimMap _ _

private theorem forget_mem_range (incl : H ⊆ G) {U W : ProjectiveChart i} (l : U ≤ W)
    (x : chartObj p H W) :
    forgetChart p incl W x ∈ Set.range (chartMap p G l) ↔ x ∈ Set.range (chartMap p H l) := by
  obtain ⟨b,hb⟩ := exists_ordered_prime H x
  subst x
  exact (chart_range_iff p G l b).trans (chart_range_iff p H l b).symm

/-- The inverse image of a projective chart under change of permutation group
is the same projective chart in the source. -/
theorem forget_chart_square (incl : H ⊆ G) (U : ProjectiveChart i) :
    IsPullback (forgetChart p incl U) (chartInclusion p H U)
      (chartInclusion p G U) (forgetGlobal p incl) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (chart_forgetGlobal p incl U)
  ext x
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨W,w,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (diagram p H) x
    have eq : chartInclusion p G U y = chartInclusion p G W (forgetChart p incl W w) := by
      exact hy.trans (congrArg (fun f : chartObj p H W ⟶ globalQuotient p G (i := i) => f w)
        (chart_forgetGlobal p incl W))
    obtain ⟨T,tu,tw,t,_,htw⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram p G)).mp eq
    obtain ⟨s,hs⟩ := (forget_mem_range p incl (leOfHom tw) w).mp ⟨t,htw⟩
    refine ⟨chartMap p H (leOfHom tu) s, ?_⟩
    change ((diagram p H).map tu ≫ colimit.ι _ U) s = (colimit.ι (diagram p H) W) w
    rw [colimit.w, ← hs]
    exact (congrArg (fun f : chartObj p H T ⟶ globalQuotient p H (i := i) => f s) (colimit.w (diagram p H) tw)).symm
  · rintro ⟨z,rfl⟩
    exact ⟨forgetChart p incl U z, (congrArg (fun f : chartObj p H U ⟶ globalQuotient p G (i := i) => f z)
      (chart_forgetGlobal p incl U)).symm⟩

instance sections_finiteType [LocallyOfFiniteType p] (U : ProjectiveChart i) :
    Algebra.FiniteType k (sections p U) := by
  apply RingHom.finiteType_algebraMap.mp
  have ht := p.finiteType_appLE (isAffineOpen_top _) (chart_affine U) (by simp)
  have he := RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2
  exact ht.comp he

instance fixedChart_finiteType {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (G : Set (Equiv.Perm ι)) : Algebra.FiniteType k (fixedChart k A G) := by
  let D := fixedChart k A G
  let B := ProductAlgebra k A ι
  let e := Subalgebra.inclusion (show invariantRing k A ι ≤ D from fun _ h s _ => h s)
  have hi : ((fixedChart k A G).val.toRingHom.comp e.toRingHom).IsIntegral :=
    (Algebra.IsInvariant.isIntegral (invariantRing k A ι) B (Equiv.Perm ι)).isIntegral
  letI : Algebra.IsIntegral D B := ⟨hi.tower_top⟩
  letI : Algebra.FiniteType k B := finiteType_product k A ι
  letI : Module.Finite D B := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨inferInstance, Algebra.FiniteType.of_restrictScalars_finiteType k D B⟩
  exact ⟨fg_of_fg_of_fg k D B Algebra.FiniteType.out (show Module.Finite D B from inferInstance).1 Subtype.val_injective⟩

private theorem fixedInclusion_finite {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (incl : H ⊆ G) : (fixedInclusion (k := k) (A := A) incl).toRingHom.Finite := by
  let D := fixedChart k A G
  let M := fixedChart k A H
  let B := ProductAlgebra k A ι
  letI : Algebra D M := (fixedInclusion (k := k) (A := A) incl).toRingHom.toAlgebra
  letI : IsScalarTower D M B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := Subalgebra.inclusion (show invariantRing k A ι ≤ D from fun _ h s _ => h s)
  have hi : ((fixedChart k A G).val.toRingHom.comp e.toRingHom).IsIntegral :=
    (Algebra.IsInvariant.isIntegral (invariantRing k A ι) B (Equiv.Perm ι)).isIntegral
  letI : Algebra.IsIntegral D B := ⟨hi.tower_top⟩
  letI : Algebra.FiniteType k B := finiteType_product k A ι
  letI : Module.Finite D B := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨inferInstance, Algebra.FiniteType.of_restrictScalars_finiteType k D B⟩
  letI : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing k D
  exact Module.Finite.of_injective (IsScalarTower.toAlgHom D M B).toLinearMap Subtype.val_injective

/-- The global forgetful map is finite, including at configurations with repetitions. -/
theorem forgetGlobal_finite [LocallyOfFiniteType p] (incl : H ⊆ G) :
    IsFinite (forgetGlobal p incl (i := i)) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) (chartCover p G)
  intro U
  have sq := (forget_chart_square p incl U).flip
  have h : IsFinite (forgetChart p incl U) :=
    (IsFinite.SpecMap_iff _).mpr (fixedInclusion_finite (k := k) (A := sections p U) incl)
  change IsFinite (pullback.snd _ _)
  rw [← sq.isoPullback_hom_snd] at h
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsFinite) sq.isoPullback.hom _).mp h

abbrev stabilizer (j : ι) : Set (Equiv.Perm ι) := {s | s j = j}

abbrev markInChart (U : ProjectiveChart i) (j : ι) : chartObj p (stabilizer j) U ⟶ X :=
  markedPointMap k (sections p U) ι j ≫ (chart_affine U).fromSpec

def evaluation (j : ι) : globalQuotient p (stabilizer j) (i := i) ⟶ X := by
  refine colimit.desc (diagram p (stabilizer j) (i := i)) ⟨X, ⟨fun U => markInChart p U j, ?_⟩⟩
  intro U V f
  change chartMap p _ (leOfHom f) ≫ markedPointMap k (sections p V) ι j ≫ _ = _ ≫ 𝟙 X
  rw [Category.comp_id, ← Category.assoc]
  have natural : chartMap p _ (leOfHom f) ≫ markedPointMap k (sections p V) ι j =
      markedPointMap k (sections p U) ι j ≫ Spec.map (X.presheaf.map (homOfLE (show U.val ≤ V.val from leOfHom f)).op) := by
    dsimp only [chartMap, markedPointMap]
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => Subtype.ext (tensorMap_coord _ j a)
  rw [natural]
  exact (Category.assoc _ _ _).trans (congrArg (markedPointMap k (sections p U) ι j ≫ ·) ((chart_affine V).map_fromSpec (chart_affine U) _))

@[reassoc] theorem chart_evaluation (j : ι) (U : ProjectiveChart i) :
    chartInclusion p (stabilizer j) U ≫ evaluation p j = markInChart p U j :=
  colimit.ι_desc _ _

end
end ConjectureEGeometry.ProjectiveQuotient
