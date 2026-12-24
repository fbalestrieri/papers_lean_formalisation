import ConjectureE.SheafLift.PicardEquations

/-! # Removing units from local equations -/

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

variable [IsIntegral X] {n : ℕ}

theorem modify_at {x : X} (hx : x ∈ A.domain) (u : (X.presheaf.stalk x)ˣ) :
    ∃ B : Frame z, ∃ hb : x ∈ B.domain,
      ratio (through_of_mem hx) (through_of_mem hb) = atField x u := by
  obtain ⟨O,ho,hr⟩ := regular_near (x := x) (a := atField x u) ⟨u,rfl⟩
  let V := A.test.hom ⁻¹ᵁ O
  let T := Support.patch A.test V
  let i := Support.into A.test V
  haveI : IsOpenImmersion T.hom :=
    inferInstanceAs (IsOpenImmersion (V.ι ≫ A.test.hom))
  have hm : x ∈ Set.range T.hom := by
    obtain ⟨t,ht⟩ := hx
    exact ⟨⟨t,show A.test.hom t ∈ O by rwa [ht]⟩,ht⟩
  obtain ⟨w,hw⟩ := realize (X := X) (T := T.left) T.hom
    (a := atField x u) (fun t => hr _ t.property)
  let B : Frame z := ⟨T,inferInstance,A.here i - UnitChart.unit T w,
    by rw [map_sub,here_proj,UnitChart.unit,proj_zero,sub_zero]⟩
  have hb : x ∈ B.domain := hm
  obtain ⟨l,hl⟩ := through_left (genericMorphism X) T (through_of_mem hb)
  have he : UnitChart.unit T w = A.here i - B.here (𝟙 T) := by
    change _ = A.here i - res _ (𝟙 T) B.lift
    rw [res_id]
    exact (sub_sub_cancel (A.here i) _).symm
  exact ⟨B,hb,(ratio_eq _ _ l hl i (𝟙 T) he).trans (hw.at_generic l hl)⟩

theorem remove_units {P : X → Frame z} (hp : ∀ t, t ∈ (P t).domain) (D : X → X.functionFieldˣ)
    (h : ∀ t, Power n t (D t))
    (e : ∀ x t, D x / D t = ratio (through_of_mem (hp x)) (through_of_mem (hp t))) :
    ∃ Q : X → Frame z, ∃ hq : ∀ t, t ∈ (Q t).domain, ∃ b : X → X.functionFieldˣ,
      ∀ x t, ratio (through_of_mem (hq x)) (through_of_mem (hq t)) = (b x / b t) ^ n := by
  choose u b he using h
  choose Q hq hQ using fun t => modify_at (hp t) (u t)
  refine ⟨Q,hq,b,fun x t => ?_⟩
  have eq := e x t
  rw [he,he,← hQ,← hQ,← div_mul_div_comm] at eq
  have a := through_of_mem (hp x)
  have a' := through_of_mem (hp t)
  have c := through_of_mem (hq x)
  have c' := through_of_mem (hq t)
  rw [div_pow]
  apply mul_left_cancel (a := ratio a c / ratio a' c')
  rw [eq]
  rw [div_mul_eq_mul_div,ratio_mul,ratio_div]

end Frame

end
end ConjectureE.SheafLift.Pic
