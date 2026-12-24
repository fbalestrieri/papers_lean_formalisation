import ConjectureE.SheafLift.FrameChange

/-! # Rational transition functions on a flat monomorphism -/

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

theorem at_point {R : CommRingCat.{0}} [IsLocalRing R] {p : Spec R ⟶ X}
    (h : p (IsLocalRing.closedPoint _) ∈ A.domain) : At p A := through_point h

theorem through_of_mem [IsIntegral X] {t : X} (h : t ∈ A.domain) :
    At (genericMorphism X) A := by
  obtain ⟨x,_⟩ := h
  haveI : Nonempty A.test.left := ⟨x⟩
  exact through_generic

theorem cross_range {t : X} (ha : t ∈ A.domain) (hb : t ∈ B.domain) :
    t ∈ Set.range (cross A B).hom := by
  obtain ⟨a,ea⟩ := ha
  obtain ⟨b,eb⟩ := hb
  obtain ⟨w,ew,_⟩ := Scheme.exists_preimage_of_isPullback (meet_square A.test B.test)
    a b (ea.trans eb.symm)
  exact ⟨w,(congrArg (fun u : (cross A B).left ⟶ X => u w)
    (MorphismProperty.Over.w (left A B)).symm).trans
      ((congrArg A.test.hom ew).trans ea)⟩

theorem ratio_realizes [IsIntegral X] (ha : At (genericMorphism X) A)
    (hb : At (genericMorphism X) B) :
    Realizes (X := X) (cross A B).hom (ratio ha hb) (coeff A B) :=
  on_open (X := X) (T := (cross A B).left) _ _ (through_left (genericMorphism X) (cross A B)
    (through_meet ha hb)).choose_spec _

variable [IsIntegral T] {f : X ⟶ T} [Flat f] [Mono f]
    {g : Spec T.functionField ⟶ X} (hg : g ≫ f = genericMorphism T)

include hg in
theorem generic_flat {x : X} (h : x ∈ A.domain) : At g A := by
  obtain ⟨t,_⟩ := h
  haveI : Nonempty A.test.left := ⟨t⟩
  obtain ⟨i,hi⟩ := flat_lift (S := A.test.left) (A.test.hom ≫ f)
  exact through_of_lift (U := A.test) (i := i)
    ((cancel_mono f).mp (by rw [Category.assoc,hi,hg]))

include hg in
theorem ratio_regular (ha : At g A) (hb : At g B) {t : X}
    (hA : t ∈ A.domain) (hB : t ∈ B.domain) : ratio ha hb ∈ Regular (f t) := by
  let W := cross A B
  obtain ⟨x,rfl⟩ := cross_range hA hB
  obtain ⟨l,hl⟩ := through_left g W (through_meet ha hb)
  have he : l ≫ W.hom ≫ f = genericMorphism T := by rw [← Category.assoc,hl,hg]
  haveI := stalk_iso (W.hom ≫ f)
  rw [ratio_eq ha hb l hl _ _ (coeff_eq A B)]
  exact (on_open l _ he (coeff A B)).regular x

include hg in
theorem ratio_section [IsIntegral Y]
    {s : Y ⟶ T} {j : Spec Y.functionField ⟶ X} (hj : j ≫ f = genericMorphism Y ≫ s)
    (ha : At g A) (hb : At g B) (hA : At j A) (hB : At j B) :
    ∃ w, atField _ w = ratio ha hb ∧ specialize s w = ratio hA hB := by
  let W := cross A B
  obtain ⟨l,hl⟩ := through_left g W (through_meet ha hb)
  obtain ⟨k,hk⟩ := through_left j W (through_meet hA hB)
  rw [ratio_eq ha hb l hl _ _ (coeff_eq A B),ratio_eq hA hB k hk _ _ (coeff_eq A B)]
  exact section_value s (W.hom ≫ f) l (by rw [← Category.assoc,hl,hg])
    k (by rw [← Category.assoc,hk,hj]) (coeff A B)

end Frame

end
end ConjectureE.SheafLift.Pic
