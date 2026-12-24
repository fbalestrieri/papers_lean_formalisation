import ConjectureE.ProjectiveSpace.NormAtlas
import ConjectureEGeometry.WeilProper

/-! # Projectivity of Weil restriction over fields of characteristic zero -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry SymmetricPowerCharts ProjectiveWeil WeilAffine
open ConjectureEGeometry.ProjectiveQuotient (sections restriction restriction_id restriction_comp)
open scoped TensorProduct
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k K)
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K))
    [IsClosedImmersion i]

theorem linear_cover [Infinite K] (x : gluedScheme b p (i := i)) :
    ∃ f : LinearForm σ K, x ∈ Set.range (chartInclusion b p (linearChart f i)) := by
  obtain ⟨U,z,rfl⟩ := (chartCover b p (i := i)).exists_eq x
  change ProjectiveChart i at U
  change PrimeSpectrum (affineRing b (sections p U)) at z
  let F := z.asIdeal.ResidueField
  letI : Module.Finite k K := Module.Finite.of_basis b
  letI : IsArtinianRing (F ⊗[k] K) := isArtinian_of_tower F inferInstance
  letI : IsArtinianRing (K ⊗[k] F) := (Algebra.TensorProduct.comm k F K).toRingEquiv.isArtinianRing
  letI : Finite (PrimeSpectrum (pointTensor b p U z)) :=
    inferInstanceAs (Finite (PrimeSpectrum (K ⊗[k] F)))
  obtain ⟨f,hf⟩ := exists_linear_chart fun y => i (targetPoint b p U z y)
  let V := linearChart f i
  have hz : z ∈ Set.range (chartMap b p (inf_le_left : U ⊓ V ≤ U)) := by
    have hu := (chart_range_iff b p (le_refl U) z).mp (by
      change z ∈ Set.range ((diagram b p).map (𝟙 U))
      rw [(diagram b p).map_id]
      exact ⟨z,rfl⟩)
    exact (chart_range_iff b p _ z).mpr fun y => ⟨hu y,hf y⟩
  obtain ⟨t,rfl⟩ := hz
  refine ⟨f,chartMap b p (inf_le_right : U ⊓ V ≤ V) t,?_⟩
  exact congrArg (fun m : chartObj b p (U ⊓ V) ⟶ gluedScheme b p (i := i) => m t)
    ((inclusion_natural b p (inf_le_right : U ⊓ V ≤ V)).trans
      (inclusion_natural b p (inf_le_left : U ⊓ V ≤ U)).symm)

/-- Projectivity of the representing scheme over k. A common linear chart
contains each finite residue-field fibre. Quasi-compactness then makes
the norm equations into a finite atlas. -/
theorem projective_weil [CharZero k] [IsProper p] :
    ProjectiveOver (structureMap b p (i := i)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI := QuasiCompact.compactSpace_of_compactSpace (structureMap b p (i := i))
  let D (f : LinearForm σ K) := (chartInclusion b p (linearChart f i)).opensRange
  have h : Set.univ ⊆ ⋃ f, (D f : Set (gluedScheme b p (i := i))) :=
    fun x _ => Set.mem_iUnion.mpr (linear_cover b p i x)
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover _ (fun f => (D f).isOpen) h
  let L := linearEquations i (fun f : T => f.val)
  apply (weilAtlas b p (i := i)).projective (normEquations b p L)
  intro x
  obtain ⟨f,hf,hx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
  exact ⟨⟨f,hf⟩,hx⟩

end
end ConjectureE.ProjectiveSpace
