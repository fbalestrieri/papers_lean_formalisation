import ConjectureE.SheafLift.SliceLifts

/-! # Vanishing on étale tests for Kummer coefficients -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.SliceTest
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 380000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {U V W D : X.Etale} {A : Ab X} {B : Ab U.left}
    (u : (etaleInverseImage U.hom).obj A ⟶ B)
open Restriction (lift_near step_near)

variable (U : X.Etale)

theorem compatible_roots (n : ℕ) :
    Compatible (U := U) (inverseImageRoots U.hom n) := by
  intro T i
  have he : Function.Bijective (𝟙 T.left : T.left ⟶ T.left).appTop.hom := by
    simpa using Function.bijective_id (α := Γ(T.left,⊤))
  let h : 𝟙 T.left ≫ T.hom = (localTest i).hom ≫ U.hom :=
    (Category.id_comp _).trans (MorphismProperty.Over.w i).symm
  refine ⟨root_injective n U.hom _ h he.1,fun x => ?_⟩
  obtain ⟨v,hv⟩ := (Units.map_bijective (f := (𝟙 T.left : T.left ⟶ T.left).appTop.hom.toMonoidHom)
    he).2 (rootUnit (T := localTest i) n x)
  exact root_from_unit n U.hom (V := localTest i) (T := T) _ h he.1 x v hv

theorem lift_second (a : integers X ⟶ two (μ X n))
    (h : rootsPullback U.hom n 2 (classOf.{0} a) = 0) :
    Lifts (μ X n) (value a U) := by
  rw [roots_class,← cohom_value,cohom_vanish] at h
  obtain ⟨v,hv⟩ := h
  apply Correspond.lifts (w := v) _ (compatible_roots U n)
  intro T j
  rw [res_value,onTest,natural]
  erw [hv,res_value]
  exact pull_value (U := T) (V := localTest j)
    U.hom _ a (𝟙 T.left) ((Category.id_comp _).trans (MorphismProperty.Over.w j).symm)

def firstSection (n : ℕ) : Sec (nextObj (μ X n)) U →+ global (nextObj (μ U.left n)) :=
  nextRoot n U.hom (V := Brauer.topTest U.left) (T := U) (𝟙 U.left) rfl

theorem lift_first (j : V ⟶ U) (x : Sec (nextObj (μ X n)) U)
    (v : Sec (mid (μ U.left n)) (localTest j))
    (h : atTest (proj _) _ v = onTest (firstSection U n x) (localTest j)) :
    ∃ a : Sec (mid (μ X n)) V, atTest (proj _) V a = res _ j x := by
  let y := atTest (Injective.ι _) U x
  have hy : atTest (last (μ X n)) U y = 0 := proj_zero _ _ _
  have e : (compare (inverseImageRoots U.hom n) (𝟙 U)).first y =
      atTest (Injective.ι _) (Brauer.topTest U.left) (firstSection U n x) := by
    let F := etaleInverseImage U.hom
    let a := mapNext F (inverseImageRoots U.hom n)
    exact pull_map (U := U) (V := Brauer.topTest U.left) U.hom a (mapMid F a)
      (Injective.ι _) (Injective.ι _) (mapMid_comm F a) (𝟙 U.left) rfl x
  have e' : (compare (inverseImageRoots U.hom n) j).first (res _ j y) =
      atTest (step _) _ v := by
    rw [(square _ j (Category.comp_id j)).first,e,step_apply,h]
    exact (natural _ (toTop (localTest j)) _).symm
  obtain ⟨z,hz,_⟩ := (compatible_roots U n).lift j _ v
    (by erw [natural,hy,map_zero]) e'
  exact ⟨z,atTest_injective (Injective.ι _) V (hz.trans (natural _ j x).symm)⟩

end
end ConjectureE.SheafLift.SliceTest
