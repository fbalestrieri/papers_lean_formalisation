import ConjectureE.SheafLift.FibrationKummer
import ConjectureE.SheafLift.LargerCoefficients

/-! # Changing the order in the Kummer boundary map -/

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
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open Third
variable {m : ℕ}

def raisePower (X : Scheme.{0}) (n m : ℕ) :
    KummerSequence.sequence X n ⟶ KummerSequence.sequence X (n*m) where
  τ₁ := larger X (dvd_mul_right n m)
  τ₂ := 𝟙 _
  τ₃ := m • 𝟙 _
  comm₁₂ := by rw [Category.comp_id]; exact larger_inclusion ..
  comm₂₃ := by
    change 𝟙 (G X) ≫ ((n*m) • 𝟙 _) = (n • 𝟙 (G X)) ≫ (m • 𝟙 _)
    rw [Category.id_comp,Preadditive.nsmul_comp,Category.id_comp,mul_smul]
    rfl

theorem increase_boundary [Epi (n • 𝟙 (G X))] [Epi ((n*m) • 𝟙 (G X))]
    (x : Pic.H X) :
    increase (dvd_mul_right n m) (Pic.boundary n x) = Pic.boundary (n*m) (m • x) := by
  have he : (Pic.power_exact (X := X) n).extClass.comp
      (Ext.mk₀.{0} (larger X (dvd_mul_right n m))) (add_zero 1) =
      (Ext.mk₀ (m • 𝟙 (G X))).comp (Pic.power_exact (n*m)).extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality _ _ (raisePower X n m)
  unfold increase Pic.boundary extPost
  rw [Ext.comp_assoc_of_third_deg_zero,he,← Pic.compose_power m x,Ext.comp_assoc_of_second_deg_zero]

theorem boundary_brauer [Epi (n • 𝟙 (G X))] (hn : 0 < n) (x : Pic.H X) :
    kummerBrauer X n hn (Pic.boundary n x) = 0 := by
  apply Subtype.ext
  change extPost (Pic.boundary n x) (kummerInclusion X n) = 0
  have he : (Pic.power_exact (X := X) n).extClass.comp
      (Ext.mk₀.{0} (kummerInclusion X n)) (add_zero 1) = 0 :=
    (Pic.power_exact n).extClass_comp
  unfold Pic.boundary extPost
  rw [Ext.comp_assoc_of_third_deg_zero,he,Ext.comp_zero]

end
end ConjectureE.SheafLift.LowDegree
