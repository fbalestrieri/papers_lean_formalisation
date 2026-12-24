import ConjectureE.SheafLift.TruncatedDirectImage

/-! # The low-degree comparison by two connecting maps -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.LowDegree
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {C D : Type 1} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
    [EnoughInjectives D]
    (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    (adj : F ⊣ G) (B : D)

variable [HasExt.{0} C] [HasExt.{0} D] {P : C}

theorem compare_shift {S : ShortComplex C} (h : S.ShortExact)
    (l : S.map F ⟶ row B) {n : ℕ} (a : Ext.{0} P S.X₃ n) :
    extPost (Ext.mapExactFunctor F (a.comp h.extClass rfl)) l.τ₁ =
      shift (extPost (a.mapExactFunctor F) l.τ₃) := by
  have he : (h.map_of_exact F).extClass.comp (Ext.mk₀ l.τ₁) (add_zero 1) =
      (Ext.mk₀ l.τ₃).comp (exact_row B).extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality _ _ l
  unfold extPost shift
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass,
    Ext.comp_assoc_of_third_deg_zero]
  exact (congrArg (fun t : Ext.{0} (F.obj S.X₃) B 1 =>
    (a.mapExactFunctor F).comp t rfl) he).trans
      (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm

variable [Epi (G.map (proj B))]

def doubleBoundary (x : P ⟶ (truncated G (nextObj B)).X₃) :
    Ext.{0} P (G.obj B) 2 :=
  ((Ext.mk₀ x).comp (truncated_exact G (nextObj B)).extClass rfl).comp
    (pushed_exact G B).extClass rfl

theorem doubleBoundary_map (x : P ⟶ (truncated G (nextObj B)).X₃) :
    extPost ((doubleBoundary G B x).mapExactFunctor F) (adj.counit.app B) =
      classOf ((adj.homEquiv _ _).symm (x ≫ intoDirect G (nextObj B))) := by
  unfold doubleBoundary
  rw [show adj.counit.app B = (fullCounit F G adj B).τ₁ from rfl,
    compare_shift F B (pushed_exact G B)]
  change shift (extPost _ (reducedCounit F G adj (nextObj B)).τ₁) = _
  rw [compare_shift F (nextObj B) (truncated_exact G (nextObj B)),Ext.mapExactFunctor_mk₀,
    extPost,Ext.mk₀_comp_mk₀,adj.homEquiv_naturality_left_symm]
  rfl

theorem compare_class {A : C} {Q : D} (u : F.obj A ⟶ B) [IsIso (adj.homEquiv _ _ u)]
    (w : F.obj P ≅ Q) (z : Q ⟶ nextObj (nextObj B))
    (x : P ⟶ (truncated G (nextObj B)).X₃)
    (hx : x ≫ intoDirect G (nextObj B) = (adj.homEquiv _ _) (w.hom ≫ z)) :
    ∃ a : Ext.{0} P A 2, extPost (extPre w.inv (a.mapExactFunctor F)) u = classOf z := by
  let e := adj.homEquiv _ _ u
  have he : F.map (inv e) ≫ u = adj.counit.app B := by
    have hu : u = F.map e ≫ adj.counit.app B := (adj.homEquiv _ _).symm_apply_apply u |>.symm
    rw [hu,← F.map_comp_assoc,IsIso.inv_hom_id,F.map_id,Category.id_comp]
  refine ⟨extPost (doubleBoundary G B x) (inv e),?_⟩
  rw [← pre_post,map_post,post_post,he,doubleBoundary_map,hx,Equiv.symm_apply_apply,
    class_pre,Iso.inv_hom_id_assoc]

end
end ConjectureE.SheafLift.LowDegree
