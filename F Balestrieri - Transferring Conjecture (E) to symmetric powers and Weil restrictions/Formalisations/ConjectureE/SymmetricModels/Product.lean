import ConjectureE.SymmetricModels.Charts

/-! # The quotient by the trivial group is the Cartesian power -/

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

omit [IsClosedImmersion i] in
def many (x : ι → (S ⟶ X)) (U : ProjectiveChart i) : S.Opens :=
  ⟨{z | ∀ j, x j z ∈ U.val},by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite (fun j => U.val.isOpen.preimage (x j).continuous)⟩

omit [IsClosedImmersion i] [DecidableEq ι] in
theorem many_cover [Infinite k] (x : ι → (S ⟶ X)) :
    TopologicalSpace.IsOpenCover (many (i := i) x) := by
  refine top_unique ?_
  intro z _
  obtain ⟨U,hU⟩ := exists_chart_for_support (i := i) (𝟙 X) (fun j => x j z)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨U,hU⟩

theorem many_lift (x : ι → (S ⟶ X)) (t : S ⟶ space k) (hx : ∀ j, x j ≫ p = t)
    (U : ProjectiveChart i) :
    ∃ a : (many x U).toScheme ⟶ globalQuotient p ε (i := i),
      a ≫ quotientStructure p ε = (many x U).ι ≫ t ∧
      ∀ j, a ≫ entry p j = (many x U).ι ≫ x j := by
  let v := (many x U).ι
  let z (j : ι) := IsOpenImmersion.lift (chart_affine U).fromSpec (v ≫ x j) (by
    rw [(chart_affine U).range_fromSpec]
    rintro _ ⟨w,rfl⟩
    exact w.property j)
  have hz (j : ι) : z j ≫ (chart_affine U).fromSpec = v ≫ x j :=
    IsOpenImmersion.lift_fac ..
  have h (j : ι) : z j ≫ spec (algebraMap k (ProjectiveQuotient.sections p U)) = v ≫ t := by
    change z j ≫ Spec.map _ = _
    rw [← affineChart_over p U,← Category.assoc,hz,Category.assoc,hx]
  let r := affine_universal (ι := ι) (k := k) (A := ProjectiveQuotient.sections p U)
  refine ⟨r.lift _ z h ≫ coordChart p U ι,?_,fun j => ?_⟩
  · rw [Category.assoc,coordChart_over,r.lift_over]
  rw [Category.assoc,coordChart_entry,← Category.assoc,r.lift_proj,hz]

theorem ordered_ext [Infinite k] {a b : S ⟶ globalQuotient p ε (i := i)}
    (h : a ≫ quotientStructure p ε = b ≫ quotientStructure p ε)
    (e : ∀ j, a ≫ entry p j = b ≫ entry p j) : a = b := by
  let x (j : ι) := a ≫ entry p j
  let C := S.openCoverOfIsOpenCover _ (many_cover (i := i) x)
  apply C.hom_ext
  intro U
  let m := (many x U).ι
  have ha : Set.range (m ≫ a) ⊆ Set.range (coordChart p U ι) := by
    rintro _ ⟨z,rfl⟩
    exact (ordered_chart_range p U _).mpr z.property
  have hb : Set.range (m ≫ b) ⊆ Set.range (coordChart p U ι) := by
    rintro _ ⟨z,rfl⟩
    apply (ordered_chart_range p U _).mpr
    intro j
    change (b ≫ entry p j) (m z) ∈ _
    rw [← e]
    exact z.property j
  let l := IsOpenImmersion.lift _ _ ha
  let r := IsOpenImmersion.lift _ _ hb
  have hl : l ≫ coordChart p U ι = m ≫ a := IsOpenImmersion.lift_fac ..
  have hr : r ≫ coordChart p U ι = m ≫ b := IsOpenImmersion.lift_fac ..
  have H : l = r := by
    apply (affine_universal (ι := ι) (k := k) (A := ProjectiveQuotient.sections p U)).ext
    · rw [← coordChart_over p U,← Category.assoc l (coordChart p U ι),← Category.assoc r (coordChart p U ι),hl,hr,
        Category.assoc m a,Category.assoc m b,h]
    intro j
    apply (cancel_mono (chart_affine U).fromSpec).mp
    rw [Category.assoc,Category.assoc,← coordChart_entry p U,
      ← Category.assoc l (coordChart p U ι),← Category.assoc r (coordChart p U ι),hl,hr,Category.assoc m a,Category.assoc m b,e]
  change m ≫ a = m ≫ b
  rw [← hl,← hr,H]

theorem ordered_product [Infinite k] :
    BrauerGeometry.Ordered.Product p (quotientStructure p (i := i) ε) (entry p (i := i)) where
  «over» := entry_over p
  universal {S} t x hx := by
    choose g hg he using many_lift (i := i) p x t hx
    let C := S.openCoverOfIsOpenCover _ (many_cover (i := i) x)
    have agree (U V : C.I₀) :
        pullback.fst (C.f U) (C.f V) ≫ g U = pullback.snd (C.f U) (C.f V) ≫ g V := by
      apply ordered_ext p
      · rw [Category.assoc,Category.assoc,hg,hg,← Category.assoc,← Category.assoc]
        exact congrArg (· ≫ t) pullback.condition
      intro j
      rw [Category.assoc,Category.assoc,he,he,← Category.assoc,← Category.assoc]
      exact congrArg (· ≫ x j) pullback.condition
    let a := C.glueMorphisms g agree
    have ha (U : C.I₀) : C.f U ≫ a = g U := C.ι_glueMorphisms g agree U
    have ho : a ≫ quotientStructure p ε = t := by
      apply C.hom_ext
      intro U
      rw [← Category.assoc,ha,hg]
      rfl
    have hπ (j) : a ≫ entry p j = x j := by
      apply C.hom_ext
      intro U
      rw [← Category.assoc,ha,he]
      rfl
    exact ⟨a,⟨ho,hπ⟩,fun b hb => ordered_ext p (hb.1.trans ho.symm)
      (fun j => (hb.2 j).trans (hπ j).symm)⟩

end Atlas
end
end ConjectureE.Symmetric
