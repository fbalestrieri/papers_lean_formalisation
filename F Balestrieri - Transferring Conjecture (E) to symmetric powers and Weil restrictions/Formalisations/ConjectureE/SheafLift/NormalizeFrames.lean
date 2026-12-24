import ConjectureE.SheafLift.MultipleFrames

/-! # Normalizing transition functions along a section -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Pic
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

open UnitChart Divisor ChowFiniteOrder

namespace Frame
variable {z : Rep X} {R : CommRingCat.{0}} {A B C : Frame z}

theorem scale_exists (p : Spec R ⟶ S) (a : S ⟶ Spec R) (e : p ≫ a = 𝟙 _) (c : Rˣ) :
    ∃ u : Γ(S,⊤)ˣ, unitValue p u = c := by
  refine ⟨unitsOf a (Units.map (Scheme.ΓSpecIso R).inv.hom.toMonoidHom c),?_⟩
  rw [← unitValue_comp,e,unitValue,Scheme.Hom.id_appTop,Category.id_comp]
  exact Units.ext (ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).inv_hom_id c.val)

variable [IsIntegral Y]
    {v : S ⟶ X} {s : Y ⟶ X}
    {j : Spec Y.functionField ⟶ S} {F : Frame (inverse v z)} {L : Frame (inverse s z)}

abbrev marked (A : Frame z) (s : Y ⟶ X) :=
  At (genericMorphism Y ≫ s) A

theorem marked_of_mem (s : Y ⟶ X) {y : Y} (h : s y ∈ A.domain) : marked A s := by
  apply at_point
  rw [Scheme.Hom.comp_apply,genericMorphism,Scheme.fromSpecStalk_closedPoint]
  exact (((genericPoint_spec Y).specializes (Set.mem_univ y)).map s.continuous).mem_open
    A.test.hom.isOpenEmbedding.isOpen_range h

variable (hj : j ≫ v = genericMorphism Y ≫ s)
    (hf : At j F) (hl : At (genericMorphism Y) L)

def scale (hj : j ≫ v = genericMorphism Y ≫ s)
    (hf : At j F) (hl : At (genericMorphism Y) L) (ha : marked A s) : Y.functionFieldˣ :=
  ratio (through_change hj ha) hf / ratio (through_change rfl ha) hl

theorem same_scale (ha : marked A s) (hb : marked B s) :
    scale hj hf hl ha = scale hj hf hl hb := by
  apply div_eq_one.mp
  rw [scale,scale,div_div_div_comm,ratio_div,ratio_div,ratio_change hj ha hb,
    ratio_change (v := s) rfl ha hb,div_self']

theorem normalize (a : S ⟶ Spec Y.functionField) (e : j ≫ a = 𝟙 _)
    (A : Frame z) (ha : marked A s) :
    ∃ u : Γ(S,⊤)ˣ, ∀ B : Frame z, ∀ hb : marked B s,
      ratio (through_change hj hb) hf / unitValue j u = ratio (through_change rfl hb) hl := by
  obtain ⟨u,hu⟩ := scale_exists j a e (scale hj hf hl ha)
  exact ⟨u,fun B hb => by rw [hu,same_scale hj hf hl ha hb,scale,div_div_cancel]⟩

end Frame

end
end ConjectureE.SheafLift.Pic
