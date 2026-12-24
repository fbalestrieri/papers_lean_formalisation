import ConjectureEGeometry.GlobalConfiguration

/-! # Reduced cycles after arbitrary field extension

A finite set of closed points on the scalar extension of an embedded projective
variety is the image of a unique set of maximal ideals in any chart containing
it. Over an infinite ground field one projective chart always suffices.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.ProjectiveQuotient
open AffineSymmetricPower SymmetricPowerCharts ZeroCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
  {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
  (K : Type u) [Field K] [Algebra k K] (U : ProjectiveChart i)
local notation "A" => sections p U
local notation "B" => BaseChange k K A

abbrev scalarChartRight : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[k] B).toRingHom)

abbrev scalarChartBase : Spec (.of B) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K B))

def scalarChart : Spec (.of B) ⟶ scalarExtension K p :=
  pullback.lift (scalarChartRight p K U ≫ (chart_affine U).fromSpec) (scalarChartBase p K U) (by
    rw [Category.assoc, affineChart_over]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (Algebra.TensorProduct.includeRight : A →ₐ[k] B).comp_algebraMap))

theorem scalarChart_square : IsPullback (scalarChartRight p K U) (scalarChart p K U)
    (chart_affine U).fromSpec (extensionProjection K p) := by
  let e := (pullbackSpecIso k K A).symm
  have affine : IsPullback (scalarChartBase p K U) (scalarChartRight p K U)
      (fieldExtensionMap (K := k) K) (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
    apply IsPullback.of_iso_pullback _ e (pullbackSpecIso_inv_fst' ..) (pullbackSpecIso_inv_snd ..)
    constructor
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (Algebra.TensorProduct.includeRight : A →ₐ[k] B).comp_algebraMap.symm)
  have scalar : IsPullback (extensionStructure K p) (extensionProjection K p) (fieldExtensionMap K) p :=
    (IsPullback.of_hasPullback p (fieldExtensionMap K)).flip
  have outside : IsPullback (scalarChart p K U ≫ extensionStructure K p)
      (scalarChartRight p K U) (fieldExtensionMap K) ((chart_affine U).fromSpec ≫ p) := by
    rw [affineChart_over]
    simpa only [scalarChart, extensionStructure, pullback.lift_snd] using affine
  exact (outside.of_right (pullback.lift_fst ..) scalar).flip

instance scalarChart_open : IsOpenImmersion (scalarChart p K U) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (scalarChart_square p K U) inferInstance

theorem scalarChart_opensRange : (scalarChart p K U).opensRange = extensionProjection K p ⁻¹ᵁ U.val := by
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback (scalarChart_square p K U) ⊤
  simpa only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange,
    IsAffineOpen.opensRange_fromSpec] using h

/-- A common affine presentation of the *given* support after scalar extension.
The equality is in the space of the projective variety over the extension field. -/
theorem exists_chart_maximal_support [Infinite k] (Z : Finset (ClosedPoint (scalarExtension K p))) :
    ∃ (V : ProjectiveChart i) (z : Finset (MaximalSpectrum (BaseChange k K (sections p V)))),
      (fun x : MaximalSpectrum (BaseChange k K (sections p V)) =>
        scalarChart p K V x.toPrimeSpectrum) '' (z : Set _) = (fun x : ClosedPoint (scalarExtension K p) => x.val) '' (Z : Set (ClosedPoint (scalarExtension K p))) := by
  classical
  obtain ⟨V,hV⟩ := exists_chart_for_support (i := i) (extensionProjection K p)
    (fun s : Z => s.val.val)
  let f := scalarChart p K V
  have inj := f.isOpenEmbedding.injective
  have liftPoint (s : Z) : ∃ t : MaximalSpectrum (BaseChange k K (sections p V)), f t.toPrimeSpectrum = s.val.val := by
    have mem : s.val.val ∈ f.opensRange := by rw [scalarChart_opensRange]; exact hV s
    obtain ⟨a,ha⟩ := mem
    have hc : IsClosed ({a} : Set _) := by
      have pre : f ⁻¹' {s.val.val} = {a} := by
        ext b
        change (f b = s.val.val) ↔ b = a
        rw [← ha, inj.eq_iff]
      rw [← pre]
      exact s.val.property.preimage f.continuous
    exact ⟨⟨a.asIdeal, (PrimeSpectrum.isClosed_singleton_iff_isMaximal a).mp hc⟩, ha⟩
  choose t ht using liftPoint
  refine ⟨V, Finset.univ.image t, ?_⟩
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨s.val,s.property,(ht s).symm⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨t ⟨s,hs⟩, Finset.mem_image.mpr ⟨⟨s,hs⟩,Finset.mem_univ _,rfl⟩,ht _⟩

end
end ConjectureEGeometry.ProjectiveQuotient
