import ConjectureE.SheafLift.OpenFrames
import ConjectureE.SheafLift.FrameIntersections

/-! # Transition functions evaluated over an arbitrary ring -/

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

abbrev cross (A B : Frame z) := Meet A.test B.test
abbrev left (A B : Frame z) : cross A B ⟶ A.test := fst _ _
abbrev right (A B : Frame z) : cross A B ⟶ B.test := snd _ _

def coeff (A B : Frame z) : Γ((cross A B).left,⊤)ˣ :=
  (A.transition B (left A B) (right A B)).choose

theorem coeff_eq (A B : Frame z) :
    UnitChart.unit _ (coeff A B) = A.here (left A B) - B.here (right A B) :=
  (A.transition B (left A B) (right A B)).choose_spec

theorem coeff_res (a : U ⟶ A.test) (b : U ⟶ B.test) (l : U ⟶ cross A B) :
    UnitChart.unit U (unitsOf l.left (coeff A B)) = A.here a - B.here b := by
  rw [unitsOf,← UnitChart.unit_res,coeff_eq,map_sub,here_res,here_res,frame_mono (l ≫ left A B) a,
    frame_mono (l ≫ right A B) b]

theorem coeff_unique (a : U ⟶ A.test) (b : U ⟶ B.test)
    {u : Γ(U.left,⊤)ˣ} (hu : UnitChart.unit U u = A.here a - B.here b)
    (l : U ⟶ cross A B) : u = unitsOf l.left (coeff A B) :=
  UnitChart.unit_injective _ (hu.trans (coeff_res a b l).symm)

variable {p : Spec R ⟶ X}

abbrev At (p : S ⟶ X) (A : Frame z) := Through p A.test

def ratio (ha : At p A) (hb : At p B) : Rˣ :=
  unitValue (through_left p (cross A B) (through_meet ha hb)).choose (coeff A B)

theorem ratio_eq (ha : At p A) (hb : At p B) (i : Spec R ⟶ U.left)
    (hi : i ≫ U.hom = p) (a : U ⟶ A.test) (b : U ⟶ B.test)
    {u : Γ(U.left,⊤)ˣ} (hu : UnitChart.unit U u = A.here a - B.here b) :
    ratio ha hb = unitValue i u := by
  obtain ⟨l⟩ := to_meet a b
  rw [coeff_unique a b hu l,← unitValue_comp,ratio]
  have E : (through_left p (cross A B) (through_meet ha hb)).choose = i ≫ l.left :=
    (cancel_mono (cross A B).hom).mp ((through_left p (cross A B) (through_meet ha hb)).choose_spec.trans
      (by rw [Category.assoc,MorphismProperty.Over.w l,hi]))
  rw [E]

theorem ratio_div (ha : At p A) (hb : At p B) (hc : At p C) :
    ratio ha hc / ratio hb hc = ratio ha hb := by
  let T := Meet (cross A B) C.test
  have ht : Through p T := through_meet (through_meet ha hb) hc
  obtain ⟨i,hi⟩ := through_left p T ht
  let a := fst (cross A B) C.test ≫ left A B
  let b := fst (cross A B) C.test ≫ right A B
  let c := snd (cross A B) C.test
  obtain ⟨u,hu⟩ := A.transition C a c
  obtain ⟨v,hv⟩ := B.transition C b c
  have e : UnitChart.unit T (u/v) = A.here a - B.here b := by
    rw [embed_div,hu,hv,sub_sub_sub_cancel_right]
  rw [ratio_eq ha hc i hi a c hu,ratio_eq hb hc i hi b c hv,ratio_eq ha hb i hi a b e,map_div]

end Frame

end
end ConjectureE.SheafLift.Pic
