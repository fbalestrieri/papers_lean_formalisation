import ConjectureE.SheafLift.SupportedGerms

/-! # Principal open tests and generic restrictions -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Support
open Infinitesimal UnitChart
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {U V W T : X.Etale} {A B : Ab X}

abbrev patch (U : X.Etale) (O : U.left.Opens) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (O.ι ≫ U.hom) (inferInstance : Etale (O.ι ≫ U.hom))

abbrev into (U : X.Etale) (O : U.left.Opens) : patch U O ⟶ U :=
  MorphismProperty.Over.homMk O.ι rfl

instance open_into (O : U.left.Opens) : IsOpenImmersion (into U O).left :=
  inferInstanceAs (IsOpenImmersion O.ι)

abbrev basic (U : X.Etale) (a : Γ(U.left,⊤)) := patch U (U.left.basicOpen a)
abbrev away (U : X.Etale) (a : Γ(U.left,⊤)) := into U (U.left.basicOpen a)

instance affine_basic [IsAffine U.left] (a : Γ(U.left,⊤)) : IsAffine (basic U a).left :=
  (isAffineOpen_top _).basicOpen a

theorem basic_nonempty [IsIntegral U.left] {a : Γ(U.left,⊤)} (ha : a ≠ 0) :
    Nonempty (basic U a).left := by
  change Nonempty ↥(U.left.basicOpen a)
  apply Set.nonempty_coe_sort.mpr
  by_contra h
  exact ha ((basicOpen_eq_bot_iff a).mp
    ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp h))

theorem basic_integral [IsIntegral U.left] {a : Γ(U.left,⊤)} (ha : a ≠ 0) :
    IsIntegral (basic U a).left := by
  haveI := basic_nonempty (U := U) ha
  exact isIntegral_of_isOpenImmersion (away U a).left

theorem basic_algebra [IsAffine U.left] (a : Γ(U.left,⊤)) :
    letI := (away U a).left.appTop.hom.toAlgebra
    IsLocalization.Away a Γ((basic U a).left,⊤) := by
  let O := U.left.basicOpen a
  let e := O.topIso.commRingCatIsoToRingEquiv
  letI := (away U a).left.appTop.hom.toAlgebra
  apply (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers a) e).mpr
  convert! (isAffineOpen_top U.left).isLocalization_basicOpen a using 1
  apply Algebra.algebra_ext
  intro x
  change e (O.ι.appTop.hom x) = _
  change (O.ι.appTop ≫ O.topIso.hom).hom x = _
  simp only [Scheme.Opens.ι_appTop,Scheme.Opens.topIso_hom,← Functor.map_comp]
  rfl

theorem factors_away (f : V ⟶ U) (a : Γ(U.left,⊤))
    (h : IsUnit (f.left.appTop.hom a)) :
    ∃ j : V ⟶ basic U a, j ≫ away U a = f := by
  apply open_lift
  change Set.range f.left ⊆ Set.range (U.left.basicOpen a).ι
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x,rfl⟩
  change x ∈ f.left ⁻¹ᵁ U.left.basicOpen a
  rw [Scheme.Hom.preimage_basicOpen]
  change x ∈ V.left.basicOpen (f.left.appTop.hom a)
  rw [Scheme.basicOpen_of_isUnit _ h]
  exact Set.mem_univ _

theorem away_unit (U : X.Etale) (a : Γ(U.left,⊤)) :
    IsUnit ((away U a).left.appTop.hom a) := unit_basic a

theorem gen_open [Nonempty U.left] {x : Sec A U} (h : gen A U x = 0) :
    ∃ (V : X.Etale) (i : V ⟶ U), IsOpenImmersion i.left ∧ Nonempty V.left ∧
      res A i x = 0 := by
  obtain ⟨T,f,hT,hf⟩ := gen_refine h (𝟙 U)
  rw [Category.comp_id] at hf
  haveI := etale_arrow f
  let O : U.left.Opens := ⟨_,f.left.isOpenMap.isOpen_range⟩
  have he : Set.range (into U O).left = Set.range f.left := O.range_ι
  obtain ⟨j,hj⟩ := open_lift f (into U O) he.ge
  haveI : Surjective j.left := by
    refine ⟨fun y => ?_⟩
    obtain ⟨t,ht⟩ := (show O.ι y ∈ Set.range f.left from y.property)
    exact ⟨t,O.ι.isOpenEmbedding.injective
      ((congrArg (fun m => m.left t) hj).trans ht)⟩
  refine ⟨_,into U O,inferInstance,Nonempty.map j.left hT,res_injective _ j ?_⟩
  rw [res_comp,hj,hf,map_zero]

theorem gen_basic [IsIntegral U.left] [IsAffine U.left] {x : Sec A U}
    (h : gen A U x = 0) : ∃ a : Γ(U.left,⊤), a ≠ 0 ∧ res A (away U a) x = 0 := by
  obtain ⟨V,i,_,⟨y⟩,hi⟩ := gen_open h
  obtain ⟨a,ha,hy⟩ := (isAffineOpen_top _).exists_basicOpen_le
    (V := i.left.opensRange) ⟨i.left y,⟨y,rfl⟩⟩ trivial
  have hne : a ≠ 0 := by
    intro he
    rw [he,Scheme.basicOpen_zero] at hy
    exact hy
  obtain ⟨j,hj⟩ := open_lift (away U a) i
    (show Set.range (U.left.basicOpen a).ι ⊆ Set.range i.left by rw [Scheme.Opens.range_ι]; exact ha)
  exact ⟨a,hne,by rw [← hj,← res_comp,hi,map_zero]⟩
end
end ConjectureE.SheafLift.Support
