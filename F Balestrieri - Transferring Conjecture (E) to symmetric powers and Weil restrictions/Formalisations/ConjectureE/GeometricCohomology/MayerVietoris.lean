import ConjectureE.GeometricCohomology.LineOnTest
import ConjectureE.GeometricCohomology.Pasting

/-! # Mayer–Vietoris for line bundles and second Kummer classes -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.SliceTest
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable (U V : X.Etale) [IsOpenImmersion U.hom] [IsOpenImmersion V.hom]
    (hc : ∀ x : X, x ∈ Set.range U.hom ∨ x ∈ Set.range V.hom)

include hc in
theorem glue_line (z : Pic.Rep U.left)
    (ht : Pic.Trivial z (localTest (Pic.fst U V))) :
    ∃ c : Pic.H X, cohomologicalPullback U.hom 1 c = Pic.cls z := by
  obtain ⟨y, hy, hv⟩ := line_on_test U z
  obtain ⟨b, hb⟩ := hv _ (Pic.fst U V) ht
  obtain ⟨w, _, hw, _⟩ := adjust_pair U V (proj (G X)) hc y 0 b (by
    rw [map_zero, sub_zero, hb])
  exact ⟨Pic.cls w, hy w hw⟩

omit [IsOpenImmersion U.hom] in
theorem testClass_sub (x y : Sec (two (μ X n)) U) :
    testClass U n (x-y) = testClass U n x - testClass U n y := by
  let f := (cohomMap _).comp
    (toGeometric n U.hom (T := U) (𝟙 U.left) (Category.id_comp _)).second
  exact map_sub f x y

include hc in
theorem glue_second (x : H U.left n 2) (y : H V.left n 2)
    (h : rootsPullback (Pic.fst U V).left n 2 x = rootsPullback (Pic.snd U V).left n 2 y) :
    ∃ a : H X n 2, rootsPullback U.hom n 2 a = x ∧ rootsPullback V.hom n 2 a = y := by
  obtain ⟨u, rfl⟩ := testClass_onto U n x
  obtain ⟨v, rfl⟩ := testClass_onto V n y
  rw [← testClass_restrict, ← testClass_restrict, ← sub_eq_zero, ← testClass_sub,
    testClass_vanish] at h
  obtain ⟨b, hb⟩ := h
  obtain ⟨z, t, hu, hv⟩ := adjust_pair U V (last (μ X n)) hc u v b hb
  refine ⟨classOf.{0} z, ?_, ?_⟩
  · rw [← testClass_value, hu]
  · rw [← testClass_value, hv, ← sub_eq_zero, ← testClass_sub, add_sub_cancel_left,
      testClass_vanish]
    exact ⟨t, rfl⟩

end
end ConjectureE.SheafLift.SliceTest
