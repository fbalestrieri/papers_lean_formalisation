import ConjectureE.SheafLift.RationalTransitions

/-! # Frames of an n-fold multiple in the Picard group -/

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

def classMap (X : Scheme.{0}) : Rep X →+ H X where
  toFun := cls
  map_zero' := by rw [cls,shift,Ext.mk₀_zero,Ext.zero_comp]
  map_add' a b := by simp only [cls,shift,Ext.mk₀_add,Ext.add_comp]

variable {n : ℕ} {z w : Rep X}

def Multiple (n : ℕ) (z w : Rep X) (b : global (mid (G X))) : Prop :=
  ∀ U : X.Etale, atTest (proj (G X)) U (onTest b U) =
    value z U - n • value w U

theorem multiple_iff :
    cls z = n • cls w ↔ ∃ b, Multiple n z w b := by
  have he : cls (z - n • w) = cls z - n • cls w := by
    change classMap X _ = classMap X _ - n • classMap X _
    rw [map_sub,map_nsmul]
  have h (U : X.Etale) : value (z - n • w) U = value z U - n • value w U := by
    rw [← res_value _ (toTop U),← sections_apply,map_sub,map_nsmul,sections_apply,
      sections_apply,map_sub,map_nsmul,res_value,res_value]
  rw [← sub_eq_zero,← he,cls_zero]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,fun U => by rw [onTest,natural,hb,res_value,h]⟩
  rintro ⟨b,hb⟩
  have E := hb (Brauer.topTest X)
  rw [← h] at E
  exact ⟨_,E⟩

namespace Frame

variable {b : global (mid (G X))} (h : Multiple n z w b)

def raised (h : Multiple n z w b) (A : Frame w) : Frame z where
  test := A.test
  isOpen := A.isOpen
  lift := onTest b A.test + n • A.lift
  eq := by rw [map_add,map_nsmul,h,A.eq,sub_add_cancel]

theorem raised_transition (A B : Frame w) (a : U ⟶ A.test) (c : U ⟶ B.test)
    {u : Γ(U.left,⊤)ˣ} (hu : UnitChart.unit _ u = A.here a - B.here c) :
    UnitChart.unit _ (u ^ n) = (raised h A).here a - (raised h B).here c := by
  change _ = res (mid (G X)) a (onTest b A.test + n • A.lift) -
    res (mid (G X)) c (onTest b B.test + n • B.lift)
  rw [embed_pow,hu,here,here,smul_sub,map_add,map_add,map_nsmul,map_nsmul,
    onTest_res,onTest_res,add_sub_add_left_eq_sub]

variable {R : CommRingCat.{0}} {p : Spec R ⟶ X}

theorem ratio_raised {A B : Frame w} (ha : At p A) (hb : At p B) :
    ratio (A := raised h A) (B := raised h B) (p := p) ha hb = (ratio ha hb) ^ n := by
  obtain ⟨i,hi⟩ := through_left p (cross A B) (through_meet ha hb)
  rw [ratio_eq (A := raised h A) (B := raised h B) ha hb i hi _ _
      (raised_transition h A B _ _ (coeff_eq A B)),
    ratio_eq ha hb i hi _ _ (coeff_eq A B),map_pow]

def full {z : Rep X} {v : global (mid (G X))}
    (h : atTest (proj (G X)) (Brauer.topTest X) v = value z _) : Frame z where
  test := Brauer.topTest X
  isOpen := inferInstanceAs (IsOpenImmersion (𝟙 X))
  lift := v
  eq := h

theorem full_mem {z : Rep X} {v : global (mid (G X))}
    (h : atTest (proj (G X)) (Brauer.topTest X) v = value z _) (x : X) :
    x ∈ (full h).domain := ⟨x,rfl⟩

end Frame

end
end ConjectureE.SheafLift.Pic
