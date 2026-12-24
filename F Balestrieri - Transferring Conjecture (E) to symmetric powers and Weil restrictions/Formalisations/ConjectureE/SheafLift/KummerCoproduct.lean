import ConjectureE.SheafLift.KummerComponent

/-! # The Kummer trace of a disjoint union -/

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
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive direct_exact

variable (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    {ι : Type} [Fintype ι] {D : ι → Scheme.{0}} (j : ∀ i, D i ⟶ X)
    [∀ i, IsFinite (j i ≫ f)] [∀ i, Flat (j i ≫ f)]
    [∀ i, LocallyOfFinitePresentation (j i ≫ f)]

theorem norm_coproduct (hc : IsColimit (Cofan.mk X j)) (n : ℕ) :
    norm f n = ∑ i, component (j i) f n ≫ norm (j i ≫ f) n := by
  apply (cancel_mono (kummerInclusion Y n)).mp
  rw [norm_inc,finiteFlatNorm_coproduct f j hc,Preadditive.comp_sum,Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [Category.assoc,norm_inc,← Category.assoc (component _ _ _),component_inc,Category.assoc]

theorem transfer_sum (N : ι → ((etaleDirectImage f).obj (μ X n) ⟶ μ Y n))
    (b : H X n r) : transfer f (∑ i, N i) r b = ∑ i, transfer f (N i) r b := by
  let L : ((etaleDirectImage f).obj (μ X n) ⟶ μ Y n) →+ H Y n r :=
    { toFun := fun w => transfer f w r b
      map_zero' := by
        change extPost _ 0 = _
        rw [extPost,Ext.mk₀_zero,Ext.comp_zero]
      map_add' := fun a c => by
        change extPost _ (a+c) = _
        rw [extPost,Ext.mk₀_add,Ext.comp_add]
        rfl }
  exact map_sum L _ _

theorem coproduct (hc : IsColimit (Cofan.mk X j)) (b : H X n r) :
    tr f n r b = ∑ i, tr (j i ≫ f) n r (rootsPullback (j i) n r b) := by
  rw [tr,norm_coproduct f j hc,transfer_sum]
  exact Finset.sum_congr rfl fun i _ => transfer_component _ _ _ _

end
end ConjectureE.SheafLift.RootTrace
