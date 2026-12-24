import ConjectureE.BrauerGeometry.TraceConfiguration
import ConjectureE.DivisionTheory.DivisionLineTest

/-! # From a Kummer splitting to a Brauer defect -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open Third RootTrace DivisionTheory.Division
variable {U : X.Etale} {n : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
local notation "G" => multiplicativeGroup

theorem power_lift (ht : ∀ a : Pic.H U.left, n • a = 0 → a = 0)
    (x : Sec (nextObj (μ X n)) U) :
    ∃ b, atTest (proj (G X)) U b = atTest (nextMap (kummerInclusion X n)) U x := by
  apply (lineTest_zero _).mp
  apply ht
  rw [← map_nsmul]
  apply (lineTest_zero _).mpr
  refine ⟨atTest (KummerChart.power X n) U x,?_⟩
  refine (congrArg (fun m => atTest m U x) (KummerChart.proj_power X n)).trans ?_
  exact KummerChart.test_nsmul _ _ _

theorem kummer_defect {Γ : Type} [Group Γ] {r : Γ → (U ⟶ U)}
    (rm : ∀ g h, r (g*h) = r g ≫ r h)
    (ht : ∀ a : Pic.H U.left, n • a = 0 → a = 0)
    (z : integers X ⟶ two (μ X n))
    (h : rootsPullback U.hom n 2 (classOf.{0} z) = 0) :
    ∃ c, HasDefect (G X) r
      (value (z ≫ nextMap (nextMap (kummerInclusion X n))) U) c := by
  let f := kummerInclusion X n
  let m := changeCoeff f U
  obtain ⟨y,hy⟩ := SliceTest.lift_second U z h
  refine has_defect rm (m.first y) ((m.last_comm y).symm.trans ?_) ?_
  · rw [hy]
    rfl
  intro g
  have he : atTest (last (μ X n)) U (res (one (μ X n)) (r g) y - y) = 0 := by
    rw [map_sub,natural,hy,res_value,sub_self]
  obtain ⟨x,hx⟩ := exact_at (nextObj (μ X n)) U _ he
  obtain ⟨b,hb⟩ := power_lift ht x
  have hk : m.first (atTest (Injective.ι _) U x) =
      atTest (Injective.ι (nextObj (G X))) U (atTest (nextMap f) U x) :=
    (changeCoeff (nextMap f) U).inc x
  refine ⟨b,?_⟩
  rw [step_apply,hb,← hk,hx,map_sub,(change_square_same f (r g)).first]

end
end ConjectureE.BrauerGeometry.Trace
