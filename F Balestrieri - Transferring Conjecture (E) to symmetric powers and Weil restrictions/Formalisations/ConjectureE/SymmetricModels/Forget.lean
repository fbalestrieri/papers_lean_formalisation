import ConjectureE.SymmetricModels.Discriminant

/-! # Comparing the ordered and unordered quotient on every chart -/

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

abbrev unordered (ι : Type) [Fintype ι] [DecidableEq ι] :=
  forgetGlobal p (i := i) (Set.subset_univ (∅ : Set (Equiv.Perm ι)))

theorem unordered_square (U : ProjectiveChart i) :
    IsPullback (forget k (ProjectiveQuotient.sections p U) ι) (coordChart p U ι)
      (unorderedChart p U ι) (unordered p (i := i) ι) := by
  let e := (allFixedEquiv (k := k) (ι := ι) (ProjectiveQuotient.sections p U)).toRingEquiv.toCommRingCatIso
  let d := (emptyIso k (ProjectiveQuotient.sections p U) ι).toRingEquiv.toCommRingCatIso
  have sm : IsPullback (forget k (ProjectiveQuotient.sections p U) ι) (Spec.map d.hom)
      (Spec.map e.hom) (forgetChart p (Set.subset_univ ε) U) := by
    apply IsPullback.of_vert_isIso
    constructor
    unfold forget spec forgetChart
    rw [← Spec.map_comp,← Spec.map_comp]
    rfl
  exact sm.paste_vert (forget_chart_square p (Set.subset_univ ε) U)

theorem unordered_surjective : Surjective (unordered p (i := i) ι) := by
  constructor
  intro z
  obtain ⟨U,u,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
    (diagram p (Set.univ : Set (Equiv.Perm ι))) z
  obtain ⟨b,hb⟩ := exists_ordered_prime (Set.univ : Set (Equiv.Perm ι)) u
  refine ⟨coordChart p U ι b,?_⟩
  change (coordChart p U ι ≫ unordered p ι) b = _
  rw [← (unordered_square p U).w]
  exact congrArg (chartInclusion p Set.univ U) hb

instance unordered_finite [LocallyOfFiniteType p] : IsFinite (unordered p (i := i) ι) :=
  forgetGlobal_finite p (Set.subset_univ ε)

theorem exists_coordChart [Infinite k] (x : space L ⟶ globalQuotient p ε (i := i)) :
    ∃ (U : ProjectiveChart i)
      (a : space L ⟶ space (ProductAlgebra k (ProjectiveQuotient.sections p U) ι)),
      a ≫ coordChart p U ι = x := by
  let t := IsLocalRing.closedPoint L
  obtain ⟨U,hU⟩ := exists_chart_for_support (i := i) (𝟙 X) (fun j => entry p j (x t))
  have h : Set.range x ⊆ Set.range (coordChart p U ι) := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z t]
    exact (ordered_chart_range p U _).mpr hU
  exact ⟨U,_,IsOpenImmersion.lift_fac _ _ h⟩

theorem ordered_injective (U : ProjectiveChart i)
    (a : space L ⟶ space (ProductAlgebra k (ProjectiveQuotient.sections p U) ι)) :
    Function.Injective (fun j => (a ≫ coordChart p U ι) ≫ entry p j) ↔
      Function.Injective (fun j => a ≫ projection k (ProjectiveQuotient.sections p U) ι j) := by
  simp only [Function.Injective,Category.assoc a (coordChart p U ι),coordChart_entry]
  constructor
  · intro h j l e
    apply h
    simpa only [Category.assoc] using congrArg (· ≫ (chart_affine U).fromSpec) e
  intro h j l e
  apply h
  apply (cancel_mono (chart_affine U).fromSpec).mp
  simpa only [Category.assoc] using e

variable [CharZero k]

theorem ordered_hit (x : space L ⟶ globalQuotient p ε (i := i)) (t : space L) :
    (x ≫ unordered p ι) t ∈ globalConfiguration p (i := i) ι ↔
      Function.Injective (fun j => x ≫ entry p j) := by
  constructor
  · intro h
    obtain ⟨U,hU⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    have hr : Set.range (x ≫ unordered p ι) ⊆ Set.range (configurationChart p U ι) := by
      rintro _ ⟨z,rfl⟩
      rw [Subsingleton.elim z t]
      exact hU
    let l := IsOpenImmersion.lift _ _ hr
    let d := (configurationOpen k (ProjectiveQuotient.sections p U) ι).ι
    have hl : (l ≫ d) ≫ unorderedChart p U ι = x ≫ unordered p ι := by
      rw [Category.assoc]; exact IsOpenImmersion.lift_fac ..
    let sq := unordered_square (ι := ι) p U
    let a := sq.lift (l ≫ d) x hl
    have ha : a ≫ coordChart p U ι = x := sq.lift_snd ..
    rw [← ha,ordered_injective]
    apply (chart_distinct _ t).mp
    rw [show a ≫ forget k (ProjectiveQuotient.sections p U) ι = l ≫ d from sq.lift_fst ..]
    exact (l t).property
  intro hi
  obtain ⟨U,a,rfl⟩ := exists_coordChart p x
  have h := (chart_distinct _ t).mpr ((ordered_injective p U a).mp hi)
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨U,⟨⟨_,h⟩,?_⟩⟩
  rw [Category.assoc,← (unordered_square p U).w,← Category.assoc]
  rfl

theorem ordered_fibre [Nonempty ι] (x y : space L ⟶ globalQuotient p ε (i := i)) :
    x ≫ unordered p ι = y ≫ unordered p ι ↔
      ∃ g : Equiv.Perm ι, ∀ j, y ≫ entry p j = x ≫ entry p (g j) := by
  obtain ⟨U,a,rfl⟩ := exists_coordChart p x
  have sq := unordered_square (ι := ι) p U
  have h (b : space L ⟶ space (ProductAlgebra k (ProjectiveQuotient.sections p U) ι)) (g : Equiv.Perm ι) :
      (∀ j, (b ≫ coordChart p U ι) ≫ entry p j = (a ≫ coordChart p U ι) ≫ entry p (g j)) ↔
      (∀ j, b ≫ projection k (ProjectiveQuotient.sections p U) ι j =
        a ≫ projection k (ProjectiveQuotient.sections p U) ι (g j)) := by
    refine forall_congr' (fun j => ?_)
    rw [Category.assoc b (coordChart p U ι),Category.assoc a (coordChart p U ι),
      coordChart_entry,coordChart_entry,← Category.assoc,← Category.assoc a,
      cancel_mono]
  constructor
  · intro e
    have H : (a ≫ forget k (ProjectiveQuotient.sections p U) ι) ≫ unorderedChart p U ι =
        y ≫ unordered p ι := by
      rw [Category.assoc,sq.w,← Category.assoc a,e]
    let b := sq.lift _ _ H
    have hb : b ≫ coordChart p U ι = y := sq.lift_snd ..
    have hc : b ≫ forget k (ProjectiveQuotient.sections p U) ι =
        a ≫ forget k (ProjectiveQuotient.sections p U) ι := sq.lift_fst ..
    obtain ⟨g,hg⟩ := (local_fibre a b).mp hc.symm
    rw [← hb]
    exact ⟨g,(h b g).mpr hg⟩
  rintro ⟨g,hg⟩
  have hr : Set.range y ⊆ Set.range (coordChart p U ι) := by
    rintro _ ⟨z,rfl⟩
    apply (ordered_chart_range p U _).mpr
    intro j
    rw [← Scheme.Hom.comp_apply,hg]
    exact (ordered_chart_range (ι := ι) p U _).mp ⟨a z,rfl⟩ (g j)
  let b := IsOpenImmersion.lift _ _ hr
  have hb : b ≫ coordChart p U ι = y := IsOpenImmersion.lift_fac ..
  rw [← hb] at hg ⊢
  have H := (local_fibre a b).mpr ⟨g,(h b g).mp hg⟩
  rw [Category.assoc a,Category.assoc b,← sq.w,← Category.assoc a,← Category.assoc b,H]

end Atlas
end
end ConjectureE.Symmetric
