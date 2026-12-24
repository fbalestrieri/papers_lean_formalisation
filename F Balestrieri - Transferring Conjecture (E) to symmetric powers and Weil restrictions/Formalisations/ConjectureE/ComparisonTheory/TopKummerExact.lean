import ConjectureE.ComparisonTheory.TraceKummer

/-! # Exactness for Kummer classes of units -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.ComparisonTheory.TopSurface
open SheafLift Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000
set_option maxRecDepth 3500

open RootTrace SheafLift.LowDegree.Nearby Trace
local notation "G" => multiplicativeGroup
variable {X Y S T V W : Scheme.{0}} {k : Type} [Field k] {n r : ℕ} [NeZero n]

omit [NeZero n] in
theorem map_of_unit_surjective (X : Scheme.{0}) :
    Function.Surjective (Trace.unitMap (X := X)) := by
  intro b
  obtain ⟨v,hv⟩ := unit_image (Brauer.topTest X) (sections (G X) b)
  refine ⟨v,(sections _).injective ?_⟩
  rw [Trace.unitMap,AddEquiv.apply_symm_apply,hv]

variable [Epi (n • 𝟙 (G X))]

omit [NeZero n] in
theorem zero_kummer (v : Γ(X,⊤)ˣ) (hv : kummer n v = 0) :
    ∃ b : Γ(X,⊤)ˣ, b ^ n = v := by
  obtain ⟨c,hc⟩ := Ext.covariant_sequence_exact₃ (integers X) (Pic.power_exact n)
    (Ext.mk₀.{0} (Trace.unitMap v)) rfl hv
  obtain ⟨z,rfl⟩ := Ext.addEquiv₀.symm.surjective c
  obtain ⟨b,rfl⟩ := map_of_unit_surjective X z
  have he : Trace.unitMap b ≫ (n • 𝟙 (G X)) = Trace.unitMap v :=
    (Ext.mk₀_bijective.{0} _ _).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans hc)
  rw [Preadditive.comp_nsmul,Category.comp_id] at he
  have e := congrArg (sections (G X)) he
  rw [map_nsmul,Trace.unitMap,Trace.unitMap,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,
    ← KummerChart.power_unit] at e
  exact ⟨b,(show Function.Injective (EtaleBrauer.unitSection X (Brauer.topTest X)) from
    (sectionsUnits _).injective) e⟩

end
end ConjectureE.ComparisonTheory.TopSurface
