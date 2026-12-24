import ConjectureE.SheafLift.NormalizeEquations

/-! # Compatible n-th roots of transition functions on the étale site -/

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

variable [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {n : ℕ}

theorem root_transition (hn : 0 < n) (ha : At (genericMorphism X) A)
    (hb : At (genericMorphism X) B) {r : X.functionFieldˣ} (he : ratio ha hb = r ^ n)
    (a : U ⟶ A.test) (b : U ⟶ B.test) :
    ∃ u : Γ(U.left,⊤)ˣ, Realizes (X := X) U.hom r u ∧
      n • UnitChart.unit U u = A.here a - B.here b := by
  obtain ⟨l⟩ := to_meet a b
  have H := (ratio_realizes ha hb).pull l.left
  rw [MorphismProperty.Over.w l,he] at H
  obtain ⟨u,hu⟩ := realize (X := X) U.hom (a := r) fun t => regular_pow hn (H.regular t)
  exact ⟨u,hu,by rw [← embed_pow,(hu.pow n).unique H]; exact coeff_res a b l⟩

abbrev tests (P : X → Frame z) (x : X) := (P x).test

theorem adjust (hn : 0 < n) {P : X → Frame z} (hp : ∀ t, t ∈ (P t).domain)
    (r : X → X.functionFieldˣ)
    (he : ∀ x t, ratio (through_of_mem (hp x)) (through_of_mem (hp t)) = (r x / r t) ^ n) :
    ∃ y : ∀ x, Sec (mid (G X)) (tests P x), ∀ (V : X.Etale) (a b : Tags (tests P) V),
      ∃ u, res (mid (G X)) a.2 (y a.1) - res (mid (G X)) b.2 (y b.1) = UnitChart.unit V u ∧
        n • UnitChart.unit V u = (P a.1).here a.2 - (P b.1).here b.2 := by
  classical
  choose d hd heq using fun (V : X.Etale) (a b : Tags (tests P) V) =>
    root_transition hn (through_of_mem (hp a.1)) (through_of_mem (hp b.1)) (he _ _) a.2 b.2
  let c (V : X.Etale) (a : Tags (tests P) V) : Sec (mid (G X)) V :=
    UnitChart.unit V (d V a (Classical.choice (show Nonempty (Tags (tests P) V) from ⟨a⟩)))
  have h (V : X.Etale) (a b : Tags (tests P) V) :
      c V a - c V b = UnitChart.unit V (d V a b) := by
    let l := Classical.choice (show Nonempty (Tags (tests P) V) from ⟨a⟩)
    have H := (hd V a b).mul (hd V b l)
    rw [div_mul_div_cancel] at H
    have e := H.unique (hd V a l)
    apply sub_eq_iff_eq_add.mpr
    change UnitChart.unit V (d V a l) = UnitChart.unit V (d V a b) + UnitChart.unit V (d V b l)
    rw [← UnitChart.unit_mul,e]
  haveI := injective_underlying (mid (G X))
  obtain ⟨y,hy⟩ := adjust_family (tests P) (I := (mid (G X)).obj) c
  refine ⟨y,fun V a b => ⟨d V a b,?_,heq V a b⟩⟩
  rw [← h]
  apply hy
  intro W l
  change _ = res (mid (G X)) l (c V a - c V b)
  rw [h,h,UnitChart.unit_res]
  have H := (hd V a b).pull l.left
  rw [MorphismProperty.Over.w l] at H
  exact congrArg (UnitChart.unit W) ((hd W (pullTag l a) (pullTag l b)).unique H)

end Frame

end
end ConjectureE.SheafLift.Pic
