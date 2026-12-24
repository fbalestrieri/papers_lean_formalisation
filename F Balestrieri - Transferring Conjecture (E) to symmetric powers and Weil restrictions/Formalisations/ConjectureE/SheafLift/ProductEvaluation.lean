import ConjectureE.SheafLift.KummerBaseChange

/-! # Kummer evaluation on a product over an algebraically closed field -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive direct_exact

variable {k : Type} [Field k] {p : X ⟶ space k} {q : Y ⟶ space k}
  {i : T ⟶ X} {f : T ⟶ Y} (sq : IsPullback i f p q)

/-- The copy of the second factor above a point on the first. -/
def slice (x : RationalPoint p) : Y ⟶ T :=
  sq.lift (q ≫ x.val) (𝟙 _) (by rw [Category.assoc, x.property, Category.comp_id, Category.id_comp])

theorem slice_fst (x : RationalPoint p) : slice sq x ≫ i = q ≫ x.val := sq.lift_fst ..

theorem slice_snd (x : RationalPoint p) : slice sq x ≫ f = 𝟙 Y := sq.lift_snd ..

end
end ConjectureE.SheafLift.RootTrace
