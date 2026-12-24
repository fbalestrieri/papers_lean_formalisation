import ConjectureE.SheafLift.ProjectivePicard

/-! # Homogeneous coordinates relative to a trivialisation -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

open Divisor Pic.Frame
variable {z : Pic.Rep (P k d)} {D : Frames z} {f : X ⟶ P k d}
    {A B : Type} [CommRing A] [CommRing B]

theorem ratio_spec {w : Pic.Rep X} {U V : Pic.Frame w} {p : space A ⟶ X}
    (l : A →+* B) (ha : At p U) (hb : At p V) (a : At (spec l ≫ p) U)
    (b : At (spec l ≫ p) V) :
    Pic.Frame.ratio a b = onUnits l (Pic.Frame.ratio ha hb) := by
  obtain ⟨i,hi⟩ := Pic.through_left p (cross U V) (Pic.through_meet ha hb)
  have he : (spec l ≫ i) ≫ (cross U V).hom = spec l ≫ p := by rw [Category.assoc,hi]
  rw [ratio_eq a b _ he _ _ (coeff_eq U V),ratio_eq ha hb _ hi _ _ (coeff_eq U V),
    spec,unitValue_spec]
  rfl

variable {p : space A ⟶ X} {c : k →+* A} {v : Fin (d+1) → A} {i j : Fin (d+1)}
    {hi : v i = 1}

theorem passes (D : Frames z) (h : p ≫ f = affinePoint c v i hi) :
    At (p ≫ f) (D.frame i) := by
  rw [h]
  unfold affinePoint ProjectiveSpace.onChart
  exact Pic.through_of_lift rfl

theorem hyper_ratio (hD : Hyper D) (h : p ≫ f = affinePoint c v i hi)
    (a : At (p ≫ f) (D.frame i)) (b : At (p ≫ f) (D.frame j)) :
    (Pic.Frame.ratio a b).val = v j := by
  let V := cross (D.frame i) (D.frame j)
  obtain ⟨l,hl⟩ := Pic.through_left _ V (Pic.through_meet a b)
  let x : Tag V := ⟨i,left (D.frame i) (D.frame j)⟩
  let y : Tag V := ⟨j,right (D.frame i) (D.frame j)⟩
  rw [ratio_eq a b l hl x.2 y.2 (hD V x y).symm]
  exact eval_trans x y l (hl.trans h)

variable {F : Pic.Frame (Pic.inverse f z)}

def Records (D : Frames z) (F : Pic.Frame (Pic.inverse f z)) (l : Fin (d+1))
    (p : space A ⟶ X) (x : A) : Prop :=
  ∃ (c : k →+* A) (v : Fin (d+1) → A) (i : Fin (d+1)) (hi : v i = 1)
    (h : p ≫ f = affinePoint c v i hi) (a : At p F),
    (Pic.Frame.ratio a (through_change rfl (passes D h))).val * v l = x

theorem records_unique (hD : Hyper D) {l : Fin (d+1)} {x y : A}
    (hx : Records D F l p x) (hy : Records D F l p y) : x = y := by
  obtain ⟨c,v,i,hi,h,a,rfl⟩ := hx
  obtain ⟨e,w,j,hj,g,b,rfl⟩ := hy
  let u := passes D h
  let t := passes D g
  let m := through_change (v := f) (t := p) rfl u
  let n := through_change (v := f) (t := p) rfl t
  have he : Pic.Frame.ratio a n = Pic.Frame.ratio a m * Pic.Frame.ratio u t := by
    rw [← ratio_mul a m n,ratio_change rfl u t]
  have hw : v l = v j * w l := affinePoint_scale (g.symm.trans h) l
  change (Pic.Frame.ratio a m).val * v l = (Pic.Frame.ratio a n).val * w l
  rw [he,Units.val_mul,hyper_ratio hD h,hw,mul_assoc]

end
end ConjectureE.SheafLift.Projective
