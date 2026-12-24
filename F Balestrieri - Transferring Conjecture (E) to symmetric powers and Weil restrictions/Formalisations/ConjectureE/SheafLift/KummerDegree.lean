import ConjectureE.SheafLift.KummerTrace

/-! # The degree formula for finite flat Kummer transfer -/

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

variable (f : X ⟶ Y)

theorem integer_cancel :
    constantDiagonal f Z ≫ (etaleDirectImage f).map ((inverseImageConstant f).inv.app Z) =
      (etaleAdj f).unit.app (integers Y) := by
  erw [constantDiagonal,Adjunction.homEquiv_unit,Category.assoc,← Functor.map_comp,
    Iso.hom_inv_id_app,(etaleDirectImage f).map_id,Category.comp_id]

theorem post_mul (b : H Y n r) (d : ℕ) : extPost b (d • 𝟙 _) = d • b := by
  induction d with
  | zero => simp [extPost]
  | succ d ih =>
    rw [succ_nsmul,succ_nsmul,extPost,Ext.mk₀_add,Ext.comp_add,Ext.comp_mk₀_id]
    exact congrArg (· + b) ih

variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

theorem degree (d : ℕ) (h : ∀ y, f.finrank y = d) (b : H Y n r) :
    tr f n r (rootsPullback f n r b) = d • b := by
  let L := etaleInverseImage f
  let D := etaleDirectImage f
  have eq := transport_ext_comp L D (𝟭 _) (etaleAdj f).unit
    (A := integers Y) (B := μ Y n) (U := integers X) (V := μ X n)
    (M := integers Y) (N := μ Y n) b
    ((inverseImageConstant f).inv.app _) (inverseImageRoots f n) (constantDiagonal f Z)
    (norm f n) (𝟙 _) (d • 𝟙 _)
    (by erw [Category.id_comp]; exact (integer_cancel f).symm)
    (by erw [← norm_degree f n d h,direct,Adjunction.homEquiv_unit,Category.assoc])
  apply eq.symm.trans
  erw [mapExt_id,extPre,Ext.mk₀_id_comp,post_mul]

theorem iso_tr (f : X ⟶ Y) [IsIso f] (b : H X n r) :
    tr f n r b = rootsPullback (inv f) n r b := by
  have E := degree f 1 (fun y => congrFun (Scheme.Hom.finrank_eq_one_of_isIso f) y)
    (rootsPullback (inv f) n r b)
  rw [← AddMonoidHom.comp_apply (rootsPullback f n r),← rootsPullback_comp,IsIso.hom_inv_id,
    rootsPullback_id,AddMonoidHom.id_apply,one_smul] at E
  exact E

theorem congr (n r : ℕ) {g : X ⟶ Y} [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    (e : f = g) : tr f n r = tr g n r := by
  subst g
  rfl

end
end ConjectureE.SheafLift.RootTrace
