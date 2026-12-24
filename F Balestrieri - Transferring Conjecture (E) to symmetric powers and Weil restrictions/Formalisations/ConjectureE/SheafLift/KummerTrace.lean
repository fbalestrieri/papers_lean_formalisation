import ConjectureE.SheafLift.RelativeLineKummer

/-! # Finite flat transfer for Kummer coefficients -/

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
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

local instance direct_right (f : X ⟶ Y) : (etaleDirectImage f).IsRightAdjoint :=
  (etaleAdj f).isRightAdjoint
local instance direct_additive (f : X ⟶ Y) : (etaleDirectImage f).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance direct_exact (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] :
    PreservesFiniteColimits (etaleDirectImage f) := finiteFlatDirectImage_exact f

abbrev direct (f : X ⟶ Y) (n : ℕ) :=
  (etaleAdj f).homEquiv _ _ (inverseImageRoots f n)

theorem direct_inc (f : X ⟶ Y) (n : ℕ) :
    direct f n ≫ (etaleDirectImage f).map (kummerInclusion X n) =
      kummerInclusion Y n ≫ unitsToDirectImage f := by
  rw [direct,← Adjunction.homEquiv_naturality_right,inverseImageRoots_inclusion,
    Adjunction.homEquiv_naturality_left]
  exact congrArg (kummerInclusion Y n ≫ ·) (Equiv.apply_symm_apply _ _)

variable (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

def norm (n : ℕ) : (etaleDirectImage f).obj (μ X n) ⟶ μ Y n :=
  kernel.lift (n • 𝟙 (G Y))
    ((etaleDirectImage f).map (kummerInclusion X n) ≫ finiteFlatNorm f) (by
      have e : (etaleDirectImage f).map (kummerInclusion X n) ≫ (n • 𝟙 _) = 0 := by
        have h := (etaleDirectImage f).congr_map (kernel.condition (n • 𝟙 (G X)))
        rw [Functor.map_comp,Functor.map_nsmul,(etaleDirectImage f).map_id,
          (etaleDirectImage f).map_zero] at h
        exact h
      rw [Category.assoc,Preadditive.comp_nsmul,Category.comp_id,
        ← Category.id_comp (finiteFlatNorm f),← Preadditive.nsmul_comp,
        ← Category.assoc,e,zero_comp])

theorem norm_inc (n : ℕ) :
    norm f n ≫ kummerInclusion Y n =
      (etaleDirectImage f).map (kummerInclusion X n) ≫ finiteFlatNorm f :=
  kernel.lift_ι _ _ _

theorem norm_degree (n d : ℕ) (h : ∀ y, f.finrank y = d) : direct f n ≫ norm f n = d • 𝟙 _ := by
  apply (cancel_mono (kummerInclusion Y n)).mp
  rw [Category.assoc,norm_inc,← Category.assoc,direct_inc,Category.assoc,
    finiteFlatNorm_degree f d h,Preadditive.comp_nsmul,Preadditive.nsmul_comp,
    Category.comp_id,Category.id_comp]

abbrev H (X : Scheme.{0}) (n r : ℕ) := Sheaf.H.{0} (μ X n) r

def transfer (w : (etaleDirectImage f).obj (μ X n) ⟶ μ Y n) (r : ℕ) :
    H X n r →+ H Y n r :=
  ((Ext.mk₀ w).postcomp _ (Nat.add_zero r)).comp
    (((Ext.mk₀ (constantDiagonal f Z)).precomp _ (Nat.zero_add r)).comp
      ((etaleDirectImage f).mapExtAddHom _ _ r))

abbrev tr (n r : ℕ) := transfer f (norm f n) r

theorem tr_kummer (b : H X n r) :
    kummerMap Y n r (tr f n r b) =
      finiteFlatCohomologicalTrace f r (kummerMap X n r b) := by
  let D := etaleDirectImage f
  change extPost (extPost (extPre (constantDiagonal f Z) (b.mapExactFunctor D))
    (norm f n)) (kummerInclusion Y n) =
    extPost (extPre (constantDiagonal f Z) ((extPost b (kummerInclusion X n)).mapExactFunctor D))
      (finiteFlatNorm f)
  rw [extPost,extPost,Ext.comp_assoc_of_third_deg_zero,Ext.mk₀_comp_mk₀,norm_inc]
  unfold extPost extPre
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero _ _ (Ext.mk₀ (finiteFlatNorm f)),Ext.mk₀_comp_mk₀]

end
end ConjectureE.SheafLift.RootTrace
