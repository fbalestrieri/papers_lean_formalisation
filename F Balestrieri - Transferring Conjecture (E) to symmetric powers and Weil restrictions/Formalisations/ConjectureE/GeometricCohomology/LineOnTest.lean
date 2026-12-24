import ConjectureE.GeometricCohomology.CocyclesOnTests

/-! # Representing a line bundle on an étale test in the ambient resolution -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.SliceTest
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable (U : X.Etale)

theorem compatible_group : Compatible (U := U) (inverseImageUnits U.hom) := by
  intro T i
  have he (v : Γ(T.left,⊤)ˣ) :
      (compare (inverseImageUnits U.hom) i).coeff (unitSection X T v) =
        unitSection U.left (localTest i) v := by
    refine (pull_units (U := T) (V := localTest i) U.hom (𝟙 T.left)
      ((Category.id_comp _).trans (MorphismProperty.Over.w i).symm) v).trans ?_
    apply congrArg (unitSection U.left (localTest i))
    apply Units.ext
    change (Scheme.Hom.appTop (𝟙 T.left)).hom (v : Γ(T.left,⊤)) = (v : Γ(T.left,⊤))
    simp
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := unit_image T x
    obtain ⟨b,rfl⟩ := unit_image T y
    rw [he,he] at e
    exact congrArg (unitSection X T)
      ((show Function.Injective (unitSection U.left (localTest i)) from
        (sectionsUnits _).injective) e)
  intro x
  obtain ⟨a,rfl⟩ := unit_image (localTest i) x
  exact ⟨_,he a⟩

abbrev unitRow := onSliceRow U (inverseImageUnits U.hom)

theorem inverse_row (z : Pic.Rep U.left) :
    ∃ l : row (G U.left) ⟶ (row (G X)).map (onSlice U),
      Pic.cls (z ≫ l.τ₃ ≫ (unitRow U).τ₃) = Pic.cls z := by
  haveI := onSlice_injective U (mid (G X))
  haveI : IsIso (unitRow U).τ₁ := LowDegree.iso_of_local_bijective _
    (fun V t => ⟨V,𝟙 _,⟨t,rfl⟩,compatible_group U _ (arrow U V)⟩)
  let l := backwardRow (onSlice U) (A := G X) (B := G U.left) (inv (unitRow U).τ₁)
  refine ⟨l, ?_⟩
  have h := shift_endomorphism (l ≫ unitRow U) (Ext.mk₀.{0} z)
  have e : (l ≫ unitRow U).τ₁ = 𝟙 _ := IsIso.inv_hom_id _
  rw [e, extPost, extPost, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀] at h
  exact h.symm

abbrev sheet (V : X.Etale) (a : V ⟶ U) : V ⟶ (ambient U).obj (localTest a) :=
  MorphismProperty.Over.homMk (𝟙 V.left)
    ((Category.id_comp _).trans (MorphismProperty.Over.w a))

abbrev back (A : Ab X) (w : integers U.left ⟶ (onSlice U).obj A) :=
  res A (sheet U U (𝟙 U)) (value w (localTest (𝟙 U)))

theorem back_res {A : Ab X} (w : integers U.left ⟶ (onSlice U).obj A)
    {V : X.Etale} (a : V ⟶ U) :
    res A a (back U A w) = res A (sheet U V a) (value w (localTest a)) := by
  let i := along a (Category.comp_id a)
  have e : a ≫ sheet U U (𝟙 U) = sheet U V a ≫ (ambient U).map i :=
    MorphismProperty.Over.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  rw [back, res_comp, e, ← res_comp]
  exact congrArg (res A (sheet U V a)) (res_value w i)

theorem line_on_test (z : Pic.Rep U.left) :
    ∃ y : Sec (nextObj (G X)) U,
      (∀ v : Pic.Rep X, value v U = y →
        cohomologicalPullback U.hom 1 (Pic.cls v) = Pic.cls z) ∧
      ∀ (V : X.Etale) (a : V ⟶ U), Pic.Trivial z (localTest a) →
        ∃ b, atTest (proj (G X)) V b = res _ a y := by
  obtain ⟨l, hl⟩ := inverse_row U z
  let w := z ≫ l.τ₃
  refine ⟨back U _ w, ?_, ?_⟩
  · intro v hv
    let T := Brauer.topTest U.left
    let D := (ambient U).obj T
    let a := arrow U T
    have e : a ≫ sheet U U (𝟙 U) = 𝟙 D := MorphismProperty.Over.Hom.ext
      (Category.comp_id (𝟙 _))
    have ev := congrArg (res (nextObj (G X)) a) hv
    rw [res_value, back, res_comp, e] at ev
    erw [res_id] at ev
    rw [Pic.pull_cls, ← hl]
    refine congrArg Pic.cls ((sections _).injective ?_)
    rw [sections_apply, sections_apply]
    have eq := pull_value (U := D) (V := T) U.hom
      (mapNext _ (inverseImageUnits U.hom)) v (𝟙 T.left) (Category.id_comp _)
    erw [ev] at eq
    exact eq.symm
  · intro V a h
    obtain ⟨c, hc⟩ := h
    let t := atTest l.τ₂ (localTest a) c
    have e : atTest (proj (G X)) ((ambient U).obj (localTest a)) t =
        value w (localTest a) := by
      have H := ConcreteCategory.congr_hom
        (congrArg (fun m => m.hom.app (op (localTest a))) l.comm₂₃) c
      change _ = atTest l.τ₃ (localTest a) (atTest (proj (G U.left)) _ c) at H
      rw [hc] at H
      exact H
    refine ⟨res _ (sheet U V a) t, ?_⟩
    rw [natural, e, back_res]
    rfl

end
end ConjectureE.SheafLift.SliceTest
