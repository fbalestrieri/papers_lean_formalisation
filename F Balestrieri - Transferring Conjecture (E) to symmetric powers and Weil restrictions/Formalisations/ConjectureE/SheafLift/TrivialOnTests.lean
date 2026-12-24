import ConjectureE.SheafLift.DirectRoots

/-! # Triviality on étale neighbourhoods and change of the base -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.LowDegree
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open CurveMap ChowFiniteOrder

theorem zero_on_test (b : H X n 2) (t : X) :
    ∃ V : X.Etale, t ∈ Set.range V.hom ∧ rootsPullback V.hom n 2 b = 0 := by
  obtain ⟨a,rfl⟩ := represented b
  obtain ⟨V,i,⟨w,hw⟩,y,hy⟩ := Restriction.lift_near (last (μ X n))
    (value a (Brauer.topTest X)) t
  have he : i.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w i)
  refine ⟨V,⟨w,by rw [← he]; exact hw⟩,?_⟩
  rw [roots_class,← cohom_value,cohom_vanish]
  rw [res_value] at hy
  let f := rootsMap n V.hom (T := V) (V := Brauer.topTest V.left) (𝟙 V.left) rfl
  have h := f.lifts (x := value a V) ⟨y,hy⟩
  erw [← pull_value (U := V) (V := Brauer.topTest V.left) V.hom (rootsSecond n V.hom) a (𝟙 V.left) rfl]
  exact h

theorem trivial_of_test (f : X ⟶ Y) (a : integers X ⟶ two (μ X n))
    (h : ∀ t : Y, ∃ U : Y.Etale, t ∈ Set.range U.hom ∧
      rootsPullback (changed f U).hom n 2 (classOf.{0} a) ∈ (rootsPullback (projTest f U) n 2).range) :
    TrivialOverBase f a := by
  intro t
  obtain ⟨U,⟨u,rfl⟩,b,hb⟩ := h t
  obtain ⟨V,⟨v,hv⟩,he⟩ := zero_on_test b u
  haveI := U.prop
  haveI := V.prop
  let W : Y.Etale := MorphismProperty.Over.mk ⊤ (V.hom ≫ U.hom)
    (inferInstance : Etale (V.hom ≫ U.hom))
  let j : W ⟶ U := MorphismProperty.Over.homMk V.hom rfl
  refine ⟨W,⟨v,congrArg U.hom hv⟩,SliceTest.lift_second _ a ?_⟩
  have e : projTest f W ≫ V.hom = (changeMap f j).left ≫ projTest f U :=
    (etaleBaseChange_square f j).w
  erw [← MorphismProperty.Over.w (changeMap f j),rootsPullback_comp,AddMonoidHom.comp_apply,
    ← hb,← AddMonoidHom.comp_apply,← rootsPullback_comp,← e,
    rootsPullback_comp,AddMonoidHom.comp_apply,he,map_zero]

end
end ConjectureE.SheafLift.LowDegree
