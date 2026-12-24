import ConjectureE.SheafLift.RationalTransitions
import ConjectureE.GeometricCohomology.LocalDivisor

/-! # Trivialising on the intersection with a neighbourhood in the ambient variety -/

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

open UnitChart Divisor ChowFiniteOrder TopologicalSpace

namespace Frame
variable {z : Rep X} {A B C : Frame z}
  [IsIntegral Y] {j : X ⟶ Y} [IsOpenImmersion j]
  {g : Spec Y.functionField ⟶ X} (hg : g ≫ j = genericMorphism Y)

include hg

theorem ratio_realizes_over (ha : At g A) (hb : At g B) :
    Realizes (X := Y) ((cross A B).hom ≫ j) (ratio ha hb) (coeff A B) := by
  obtain ⟨l, hl⟩ := through_left g _ (through_meet ha hb)
  have he : l ≫ (cross A B).hom ≫ j = genericMorphism Y := by rw [← Category.assoc,hl,hg]
  rw [ratio_eq ha hb l hl _ _ (coeff_eq A B)]
  exact on_open l _ he _

theorem adjusted_agree (ha : At g A) (hb : At g B)
    {r t : Y.functionFieldˣ} (he : ratio ha hb = r / t)
    (a : U ⟶ A.test) (b : U ⟶ B.test)
    {u v : Γ(U.left,⊤)ˣ} (hu : Realizes (U.hom ≫ j) r u)
    (hv : Realizes (U.hom ≫ j) t v) :
    A.here a - UnitChart.unit U u = B.here b - UnitChart.unit U v := by
  obtain ⟨l⟩ := to_meet a b
  have H := (ratio_realizes_over hg ha hb).pull l.left
  rw [← Category.assoc, MorphismProperty.Over.w l, he] at H
  have e := H.mul hv
  rw [div_mul_cancel] at e
  have E := congrArg (UnitChart.unit U) (hu.unique e)
  rw [UnitChart.unit_mul] at E
  erw [coeff_res a b l] at E
  rw [E]
  abel

theorem trivial_of_equations (P : X → Frame z) (hp : ∀ t, t ∈ (P t).domain)
    (r : X → Y.functionFieldˣ)
    (he : ∀ x t, ratio (generic_flat hg (hp x)) (generic_flat hg (hp t)) = r x / r t)
    (h : ∀ x t, t ∈ Set.range U.hom → t ∈ (P x).domain → r x ∈ Regular (j t)) :
    Trivial z U := by
  let V (x : X) := Meet U (P x).test
  let i (x : X) : V x ⟶ U := fst _ _
  let a (x : X) : V x ⟶ (P x).test := snd _ _
  have hc : Covers i := by
    intro t
    let x := U.hom t
    obtain ⟨b, hb⟩ := hp x
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback (meet_square U (P x).test)
      t b hb.symm
    exact ⟨x, w, hw⟩
  have hr (x : X) (t : (V x).left) : r x ∈ Regular (((V x).hom ≫ j) t) := by
    apply h
    · exact through_of_lift (MorphismProperty.Over.w (i x)) (Set.mem_range_self t)
    · exact through_of_lift (MorphismProperty.Over.w (a x)) (Set.mem_range_self t)
  choose u hu using fun x => realize ((V x).hom ≫ j) (hr x)
  let d := fun x => (P x).here (a x) - UnitChart.unit (V x) (u x)
  have hd {W : X.Etale} {x y : X} (b : W ⟶ V x) (c : W ⟶ V y) :
      res _ b (d x) = res _ c (d y) := by
    have H := (hu x).pull b.left
    have K := (hu y).pull c.left
    rw [← Category.assoc, MorphismProperty.Over.w] at H K
    unfold d
    rw [map_sub, map_sub, here_res, here_res, UnitChart.unit_res, UnitChart.unit_res]
    exact adjusted_agree hg _ _ (he x y) _ _ H K
  obtain ⟨v, hv⟩ := glue_cover i hc d (by intro W x y b c _; exact hd b c)
  refine ⟨v, eq_cover i hc fun x => ?_⟩
  rw [← natural, hv, res_value]
  unfold d
  rw [map_sub, here_proj, UnitChart.unit, proj_zero, sub_zero]

theorem trivial_near [Nonempty X] [NoetherianSpace Y] (z : Rep X) (y : Y)
    [UniqueFactorizationMonoid (Y.presheaf.stalk y)] :
    ∃ V : Y.Opens, y ∈ V ∧ ∀ U : X.Etale,
      Set.range (U.hom ≫ j) ⊆ V → Trivial z U := by
  choose P hp using near z
  let D := fun i : X => j '' (P i).domain
  have hD (i) : IsOpen (D i) := j.isOpenMap _ (P i).test.hom.isOpenMap.isOpen_range
  let x₀ : X := Classical.arbitrary X
  let d := fun i : X => ratio (generic_flat hg (hp i)) (generic_flat hg (hp x₀))
  have e (i l) : d i / d l = ratio (generic_flat hg (hp i)) (generic_flat hg (hp l)) :=
    ratio_div _ _ _
  have hd : ∀ i l t, t ∈ D i → t ∈ D l → d i / d l ∈ Regular t := by
    rintro i l _ ⟨t, ht, rfl⟩ ⟨q, hq, eq⟩
    obtain rfl := j.isOpenEmbedding.injective eq
    rw [e]
    exact ratio_regular hg _ _ ht hq
  obtain ⟨b, V, hy, hv⟩ := local_equation D hD d hd y
  refine ⟨V, hy, fun U hU => trivial_of_equations hg P hp (fun i => d i / b)
    (fun i l => by rw [div_div_div_cancel_right, e]) ?_⟩
  rintro i _ ⟨t, rfl⟩ h
  exact hv i _ (hU (Set.mem_range_self t)) ⟨_, h, rfl⟩

end Frame

end
end ConjectureE.SheafLift.Pic
