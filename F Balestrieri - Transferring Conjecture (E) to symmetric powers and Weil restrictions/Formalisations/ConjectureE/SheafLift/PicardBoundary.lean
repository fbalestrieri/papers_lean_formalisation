import ConjectureE.SheafLift.PicardRestrictions

/-! # Naturality and exactness of the Kummer boundary on the Picard group -/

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

variable {n : ℕ} [Epi (n • 𝟙 (G X))] [Epi (n • 𝟙 (G Y))]

theorem power_exact (n : ℕ) [Epi (n • 𝟙 (G X))] :
    (KummerSequence.sequence X n).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) (inferInstanceAs
    (Mono (kernel.ι (n • 𝟙 (G X))))) (inferInstanceAs (Epi (n • 𝟙 (G X))))

def boundary (n : ℕ) [Epi (n • 𝟙 (G X))] (x : H X) : Sheaf.H.{0} (rootsOfUnity X n) 2 :=
  x.comp (power_exact n).extClass rfl

theorem of_kernel (v : Sheaf.H.{0} (rootsOfUnity X n) 2)
    (h : kummerMap X n 2 v = 0) : ∃ t : H X, boundary n t = v :=
  Ext.covariant_sequence_exact₁ (integers X) (power_exact n) v h (show 1+1=2 from rfl)

omit [Epi (n • 𝟙 (G X))] [Epi (n • 𝟙 (G Y))] in
def power_map (p : X ⟶ Y) (n : ℕ) :
    (KummerSequence.sequence Y n).map (etaleInverseImage p) ⟶ KummerSequence.sequence X n where
  τ₁ := inverseImageRoots p n
  τ₂ := inverseImageUnits p
  τ₃ := inverseImageUnits p
  comm₁₂ := inverseImageRoots_inclusion p n
  comm₂₃ := by
    change inverseImageUnits p ≫ (n • 𝟙 _) = (etaleInverseImage p).map (n • 𝟙 _) ≫ inverseImageUnits p
    rw [Functor.map_nsmul,(etaleInverseImage p).map_id,Preadditive.comp_nsmul,Preadditive.nsmul_comp,
      Category.id_comp,Category.comp_id]

theorem boundary_natural (p : X ⟶ Y) (x : H Y) :
    rootsPullback p n 2 (boundary n x) = boundary n (cohomologicalPullback p 1 x) := by
  let F := etaleInverseImage p
  have he : ((power_exact (X := Y) n).map_of_exact F).extClass.comp
      (Ext.mk₀.{0} (inverseImageRoots p n)) (add_zero 1) =
      (Ext.mk₀ (inverseImageUnits p)).comp (power_exact n).extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality _ _ (power_map p n)
  change extPost (extPre ((inverseImageConstant p).inv.app Z)
    ((boundary n x).mapExactFunctor F)) (inverseImageRoots p n) =
    boundary n (extPost (extPre ((inverseImageConstant p).inv.app Z)
      (x.mapExactFunctor F)) (inverseImageUnits p))
  unfold boundary extPost extPre
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass,
    ← Ext.comp_assoc _ _ _ (zero_add 1) rfl rfl,
    Ext.comp_assoc_of_third_deg_zero,he,Ext.comp_assoc_of_second_deg_zero]

end
end ConjectureE.SheafLift.Pic
