import ConjectureE.ComparisonTheory.TopPullLocal

/-! # Kummer symbols and their naturality under base change -/

namespace ConjectureE.ComparisonTheory.Trace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry
open ConjectureE.SheafLift
variable {X Y S T : Scheme.{0}} {A B C D : Ab X} {n i j k : ℕ}
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open SheafLift.Boundary SheafLift.RootTrace SheafLift.LowDegree
open Infinitesimal
attribute [local instance] inverse_additive inverse_left

open Module

open MayerVietoris
local notation "G" => multiplicativeGroup

open GeometricCohomology.Jet.Analytification.Comparison

def unitMap (u : Γ(X,⊤)ˣ) : integers X ⟶ G X :=
  (sections _).symm (EtaleBrauer.unitSection X (Brauer.topTest X) u)

theorem unitMap_pull (f : Y ⟶ X) (u : Γ(X,⊤)ˣ) :
    pullGlobal f (inverseImageUnits f) (unitMap u) = unitMap (Pic.unitPull f u) := by
  apply (sections _).injective
  let T := Brauer.topTest X
  let V := Brauer.topTest Y
  have he : f ≫ T.hom = V.hom ≫ f := (Category.comp_id _).trans (Category.id_comp _).symm
  have hu : value (unitMap u) T = EtaleBrauer.unitSection X T u :=
    (sections _).apply_symm_apply _
  rw [sections_apply,← pull_value (U := T) (V := V) _ _ _ f he,hu,pull_units]
  exact ((sections _).apply_symm_apply _).symm

def kummer (n : ℕ) [Epi (n • 𝟙 (G X))] (u : Γ(X,⊤)ˣ) : H X n 1 :=
  (Ext.mk₀ (unitMap u)).comp (Pic.power_exact n).extClass rfl

theorem kummer_pull (f : Y ⟶ X) [Epi (n • 𝟙 (G X))] [Epi (n • 𝟙 (G Y))]
    (u : Γ(X,⊤)ˣ) :
    rootsPullback f n 1 (kummer n u) = kummer n (Pic.unitPull f u) := by
  refine (boundary_pull f (Pic.power_exact n) (Pic.power_exact n)
    (Pic.power_map f n) (Ext.mk₀ (unitMap u))).trans ?_
  change (pullClass _ (inverseImageUnits f) _).comp _ _ = _
  rw [pullClass_zero,unitMap_pull]
  rfl

end
end ConjectureE.ComparisonTheory.Trace
