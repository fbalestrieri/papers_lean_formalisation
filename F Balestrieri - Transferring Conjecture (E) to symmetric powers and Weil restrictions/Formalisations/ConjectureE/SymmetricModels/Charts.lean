import ConjectureE.SymmetricModels.Local

/-! # Affine charts and coordinate maps of the quotient by the trivial group -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open AffineSymmetricPower ProjectiveQuotient SymmetricPowerCharts
attribute [local instance] MvPolynomial.gradedAlgebra
namespace Atlas
variable {σ ι : Type} [Fintype ι] [DecidableEq ι] (p : X ⟶ space k)
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
local notation "ε" => (∅ : Set (Equiv.Perm ι))

def emptyIso (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    fixedChart k A (∅ : Set (Equiv.Perm ι)) ≃ₐ[k] ProductAlgebra k A ι :=
  AlgEquiv.ofBijective (fixedChart k A _).val
    ⟨Subtype.val_injective,fun a => ⟨⟨a,fun _ h => h.elim⟩,rfl⟩⟩

abbrev coordChart (U : ProjectiveChart i) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  spec (emptyIso k (ProjectiveQuotient.sections p U) ι).toRingEquiv.toRingHom ≫
    chartInclusion p (∅ : Set (Equiv.Perm ι)) U

instance coordChart_open (U : ProjectiveChart i) :
    IsOpenImmersion (coordChart p U ι) := by
  let e := (emptyIso k (ProjectiveQuotient.sections p U) ι).toRingEquiv.toCommRingCatIso
  change IsOpenImmersion (Spec.map e.hom ≫ chartInclusion p ε U)
  infer_instance

abbrev entry (j : ι) :=
  forgetGlobal p (i := i) (Set.empty_subset (stabilizer j)) ≫ ProjectiveQuotient.evaluation p j

theorem entry_over (j : ι) :
    entry p (i := i) j ≫ p = quotientStructure p (i := i) ε := by
  rw [entry,Category.assoc,evaluation_over,forgetGlobal_over]

theorem coordChart_over (U : ProjectiveChart i) :
    coordChart p U ι ≫ quotientStructure p (i := i) ε =
      spec (algebraMap k (ProductAlgebra k (ProjectiveQuotient.sections p U) ι)) := by
  rw [coordChart,Category.assoc,chart_structure]
  change spec _ ≫ spec _ = _
  rw [spec_comp]
  rfl

theorem coordChart_entry (U : ProjectiveChart i) (j : ι) :
    coordChart p U ι ≫ entry p j = projection k (ProjectiveQuotient.sections p U) ι j ≫
      (chart_affine U).fromSpec := by
  rw [coordChart,entry,Category.assoc,chart_forgetGlobal_assoc,chart_evaluation,
    markInChart,← Category.assoc _ _ (chart_affine U).fromSpec]
  rw [← Category.assoc]
  congr 1
  unfold spec forgetChart markedPointMap projection
  rw [← Spec.map_comp,← Spec.map_comp]
  rfl

theorem ordered_chart_range (U : ProjectiveChart i) (x : globalQuotient p ε (i := i)) :
    x ∈ Set.range (coordChart p U ι) ↔ ∀ j, entry p j x ∈ U.val := by
  constructor
  · rintro ⟨y,rfl⟩ j
    rw [← Scheme.Hom.comp_apply,coordChart_entry]
    exact (chart_affine U).range_fromSpec.le ⟨_,rfl⟩
  intro h
  obtain ⟨V,v,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (diagram p ε) x
  obtain ⟨b,hb⟩ := exists_ordered_prime ε v
  have he : ∀ j, ((projection k (ProjectiveQuotient.sections p V) ι j ≫
      (chart_affine V).fromSpec) b) ∈ (U ⊓ V).val := by
    intro j
    rw [← coordChart_entry]
    constructor
    · change entry p j (chartInclusion p ε V (PrimeSpectrum.comap (fixedChart k (ProjectiveQuotient.sections p V) ε).val.toRingHom b)) ∈ U.val
      rw [hb]
      exact h j
    rw [coordChart_entry]
    exact (chart_affine V).range_fromSpec.le ⟨_,rfl⟩
  obtain ⟨z,hz⟩ := (chart_range_iff p ε (inf_le_right : U ⊓ V ≤ V) b).mpr he
  let l := homOfLE (inf_le_left : U ⊓ V ≤ U)
  let r := homOfLE (inf_le_right : U ⊓ V ≤ V)
  obtain ⟨a,ha⟩ := exists_ordered_prime ε ((diagram p ε).map l z)
  refine ⟨a,?_⟩
  change chartInclusion p ε U (PrimeSpectrum.comap (fixedChart k (ProjectiveQuotient.sections p U) ε).val.toRingHom a) = chartInclusion p ε V v
  rw [ha,← hb,← hz]
  change ((diagram p ε).map l ≫ colimit.ι _ U) z = ((diagram p ε).map r ≫ colimit.ι _ V) z
  rw [colimit.w,colimit.w]

end Atlas
end
end ConjectureE.Symmetric
