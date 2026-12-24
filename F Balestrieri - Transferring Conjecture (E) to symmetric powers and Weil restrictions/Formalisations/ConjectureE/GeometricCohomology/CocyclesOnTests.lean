import ConjectureE.GeometricCohomology.EtaleSlice
import ConjectureE.GeometricCohomology.ComparisonRows
import ConjectureE.SheafLift.DirectRoots

/-! # Cocycles on étale tests represent all second Kummer classes -/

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
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

instance slice_additive (U : X.Etale) : (onSlice U).Additive where
  map_add := by intros; rfl

variable (U : X.Etale) {A : Ab X} {B : Ab U.left}
    (b : (etaleInverseImage U.hom).obj A ⟶ B)

def onSliceMap : (onSlice U).obj A ⟶ B :=
  ⟨{ app := fun V => AddCommGrpCat.ofHom (pull U.hom b (U := (ambient U).obj V.unop)
        (V := V.unop) (𝟙 V.unop.left) (Category.id_comp _))
     naturality := fun _ _ f => by
       apply AddCommGrpCat.ext
       exact pull_nat U.hom b _ _ _ _ ((ambient U).map f.unop) f.unop
         ((Category.id_comp _).trans (Category.comp_id _).symm) }⟩

theorem onSliceMap_comm {A' : Ab X} {B' : Ab U.left}
    (b' : (etaleInverseImage U.hom).obj A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B')
    (h : (etaleInverseImage U.hom).map u ≫ b' = b ≫ v) :
    (onSlice U).map u ≫ onSliceMap U b' = onSliceMap U b ≫ v := by
  apply hom_ext
  intro V x
  exact pull_map U.hom b b' u v h (U := (ambient U).obj V) (V := V) (𝟙 V.left)
    (Category.id_comp _) x

def onSliceRow : (row A).map (onSlice U) ⟶ row B where
  τ₁ := onSliceMap U b
  τ₂ := onSliceMap U (mapMid _ b)
  τ₃ := onSliceMap U (mapNext _ b)
  comm₁₂ := (onSliceMap_comm U b _ _ _ (mapMid_comm _ b)).symm
  comm₂₃ := (onSliceMap_comm U _ _ _ _ (mapNext_comm _ b)).symm

theorem slice_onto (hb : Compatible (U := U) b) (x : Sheaf.H.{0} B 2) :
    ∃ z : Sec (two A) U, cohom B ((compare b (𝟙 U)).second z) = x := by
  haveI := onSlice_injective U (mid A)
  haveI := onSlice_injective U (one A)
  have he : IsIso (onSliceMap U b) := LowDegree.iso_of_local_bijective _
    (fun V t => ⟨V,𝟙 _,⟨t,rfl⟩,hb _ (arrow U V)⟩)
  obtain ⟨z,hz⟩ := compare_onto (onSlice U) (A := A) (B := B) (onSliceRow U b)
    (onSliceRow U (mapNext _ b)) he rfl x
  let V := Brauer.topTest U.left
  let i : (ambient U).obj V ⟶ U := arrow U V
  let j : U ⟶ (ambient U).obj V := MorphismProperty.Over.homMk (𝟙 U.left)
    ((Category.id_comp _).trans (Category.id_comp _))
  let w : Sec (two A) ((ambient U).obj V) := value z V
  refine ⟨res _ j w,?_⟩
  have hj : j ≫ i = 𝟙 U := MorphismProperty.Over.Hom.ext (Category.id_comp _)
  rw [(square b j hj).second]
  have e : along j hj = 𝟙 (localTest i) := MorphismProperty.Over.Hom.ext rfl
  erw [e,res_id]
  exact (cohom_value (z ≫ (onSliceMap U (mapNext _ (mapNext _ b))))).trans hz

abbrev testClass (n : ℕ) (z : Sec (two (μ X n)) U) :=
  geometricClass n U.hom (T := U) (𝟙 U.left) (Category.id_comp _) z

theorem testClass_onto (n : ℕ) :
    Function.Surjective (testClass U n : _ → H U.left n 2) :=
  slice_onto U _ (compatible_roots U n)

theorem testClass_vanish (z : Sec (two (μ X n)) U) :
    testClass U n z = 0 ↔ Lifts (μ X n) z := by
  rw [testClass,geometricClass,cohom_vanish]
  constructor
  · rintro ⟨v,hv⟩
    apply Correspond.lifts (w := v) _ (compatible_roots U n)
    intro T j
    rw [(square _ j (Category.comp_id j)).second]
    unfold onTest
    erw [natural,hv]
    rfl
  · exact (toGeometric n U.hom (T := U) (𝟙 U.left) (Category.id_comp _)).lifts

theorem testClass_restrict {V : X.Etale} (a : V ⟶ U) (z : Sec (two (μ X n)) U) :
    testClass V n (res _ a z) = rootsPullback a.left n 2 (testClass U n z) := by
  unfold testClass
  exact (geometric_res n V.hom (𝟙 V.left) (Category.id_comp _) a.left
    (MorphismProperty.Over.w a) a (Category.id_comp _) z).trans
      (geometric_natural n U.hom a.left (𝟙 U.left) (Category.id_comp _) z V.hom a.left
        (MorphismProperty.Over.w a) (Category.comp_id _)).symm

theorem testClass_value (z : integers X ⟶ two (μ X n)) :
    testClass U n (value z U) = rootsPullback U.hom n 2 (classOf.{0} z) := by
  rw [roots_class,← cohom_value]
  exact congrArg (cohom _) (pull_value U.hom (rootsSecond n U.hom) z
    (U := U) (V := Brauer.topTest U.left) (𝟙 U.left) rfl)

end
end ConjectureE.SheafLift.SliceTest
