import ConjectureE.SheafLift.FrameRatios

/-! # Change of base for local transition functions -/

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
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

open UnitChart Divisor ChowFiniteOrder

namespace Frame
variable {z : Rep X} {R : CommRingCat.{0}} {A B C : Frame z}

variable {p : Spec R ⟶ X}

theorem ratio_self (ha : At p A) : ratio ha ha = 1 :=
  (ratio_div ha ha ha).symm.trans (div_self' _)

theorem ratio_mul (ha : At p A) (hb : At p B) (hc : At p C) :
    ratio ha hb * ratio hb hc = ratio ha hc :=
  (div_eq_iff_eq_mul.mp (ratio_div ha hb hc)).symm

theorem through_change {t : T ⟶ Y} {i : T ⟶ X} {v : Y ⟶ X} (h : t ≫ v = i) (ha : At i A) :
    At t (A.change v) := by
  change Set.range t ⊆ (A.change v).domain
  rw [domain_change]
  rintro _ ⟨x,rfl⟩
  exact ha (show v (t x) ∈ Set.range i from ⟨x,congrArg (fun u : T ⟶ X => u x) h.symm⟩)

theorem change_unit (v : Y ⟶ X) (u : Γ(U.left,⊤)ˣ) :
    (cmp v U).zero (UnitChart.unit _ u) =
      UnitChart.unit _ (unitsOf (pullback.fst U.hom v) u) := by
  rw [UnitChart.unit,ChainMap.inc]
  exact congrArg (atTest (Injective.ι (G Y)) _) (coeff_on_unit v U u)

theorem change_transition (v : Y ⟶ X) (a : U ⟶ A.test) (b : U ⟶ B.test)
    {u : Γ(U.left,⊤)ˣ} (hu : UnitChart.unit U u = A.here a - B.here b) :
    UnitChart.unit (changed v U) (unitsOf (pullback.fst U.hom v) u) =
      (A.change v).here (changeMap v a) - (B.change v).here (changeMap v b) := by
  rw [← change_unit,hu,map_sub,here,here,(cmp_square v a).zero,(cmp_square v b).zero]
  rfl

theorem ratio_change {v : Y ⟶ X} {q : Spec R ⟶ Y} (h : q ≫ v = p)
    (ha : At p A) (hb : At p B) (a : At q (A.change v)) (b : At q (B.change v)) :
    ratio a b = ratio ha hb := by
  let W := cross A B
  obtain ⟨i,hi⟩ := through_left p W (through_meet ha hb)
  let c := pullback.lift i q (hi.trans h.symm)
  have hc : c ≫ (changed v W).hom = q := pullback.lift_snd ..
  rw [ratio_eq a b c hc _ _ (change_transition v (left A B) (right A B) (coeff_eq A B)),
    ratio_eq ha hb i hi _ _ (coeff_eq A B)]
  erw [← unitValue_comp]
  rw [show c ≫ pullback.fst W.hom v = i from pullback.lift_fst ..]
  rfl

end Frame

end
end ConjectureE.SheafLift.Pic
