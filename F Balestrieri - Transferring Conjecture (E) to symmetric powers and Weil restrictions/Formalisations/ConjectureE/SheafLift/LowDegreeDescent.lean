import ConjectureE.SheafLift.LocalDirectImage
import ConjectureE.SheafLift.DirectBoundary

/-! # Descent of Kummer classes trivial locally over the base -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.LowDegree
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable (f : X ⟶ Y)

def VanishingFirst (n : ℕ) : Prop :=
  LocallyOnto ((etaleDirectImage f).map (proj (μ X n)))

def TrivialOverBase (z : integers X ⟶ two (μ X n)) : Prop :=
  ∀ y : Y, ∃ U : Y.Etale, y ∈ Set.range U.hom ∧
    Lifts (μ X n) (value z ((etaleBaseChange f).obj U))

theorem factor_forward (z : integers X ⟶ two (μ X n)) (h : TrivialOverBase f z) :
    ∃ a, a ≫ intoDirect (etaleDirectImage f) (nextObj (μ X n)) = forward f z := by
  let D := etaleDirectImage f
  let P := nextObj (μ X n)
  apply factor_of_local
  intro y
  obtain ⟨U,hu,a,ha⟩ := h y
  refine ⟨U,hu,atTest (truncated D P).g U a,?_⟩
  change atTest ((truncated D P).g ≫ intoDirect D P) U a = _
  rw [intoDirect_comm,forward_value]
  exact ha

theorem low_degree [IsIso (direct f n)] (h₁ : VanishingFirst f n)
    (z : integers X ⟶ two (μ X n)) (h : TrivialOverBase f z) :
    classOf.{0} z ∈ (rootsPullback f n 2).range := by
  haveI := epi_of_locallyOnto _ h₁
  obtain ⟨a,ha⟩ := factor_forward f z h
  exact compare_class (etaleInverseImage f) (etaleDirectImage f) (etaleAdj f) (μ X n)
    (inverseImageRoots f n) ((inverseImageConstant f).app Z) z a ha

end
end ConjectureE.SheafLift.LowDegree
