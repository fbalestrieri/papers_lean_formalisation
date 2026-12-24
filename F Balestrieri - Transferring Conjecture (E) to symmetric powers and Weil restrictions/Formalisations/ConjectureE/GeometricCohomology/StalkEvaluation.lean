import ConjectureE.GeometricCohomology.NodeStalk

/-! # Linear evaluation of stalks by compatible local formulae -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K V H W : Type} [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup H] [Module K H]
    [AddCommGroup W] [Module K W]

variable {X Y : TopCat.{0}} {F G : X.Sheaf (ModuleCat.{0} K)} {x : X}

variable {A : X.Presheaf (ModuleCat.{0} K)}

/-- Local evaluations compatible with restriction to smaller neighbourhoods. -/
structure Evaluation (A : X.Presheaf (ModuleCat.{0} K)) (x : X)
    (V : Type) [AddCommGroup V] [Module K V] where
  map : ∀ (U : Opens X), x ∈ U → (A.obj (op U) ⟶ ModuleCat.of K V)
  res : ∀ {U W : Opens X} (i : W ⟶ U) (h : x ∈ W),
    A.map i.op ≫ map W h = map U (i.le h)

/-- Descend the local evaluation through the colimit defining the stalk. -/
def Evaluation.cocone (e : Evaluation A x V) :
    Cocone ((OpenNhds.inclusion x).op ⋙ A) where
  pt := ModuleCat.of K V
  ι :=
    { app U := e.map U.unop.1 U.unop.2
      naturality := by
        intro U W i
        exact (e.res (U := U.unop.1) (W := W.unop.1) i.unop W.unop.2).trans
          (Category.comp_id _).symm }

def Evaluation.linear (e : Evaluation A x V) : ↥(A.stalk x) →ₗ[K] V :=
  (colimit.desc _ e.cocone).hom

theorem Evaluation.on_germ (e : Evaluation A x V) (U : Opens X) (h : x ∈ U)
    (s : A.obj (op U)) : e.linear (A.germ U x h s) = e.map U h s := by
  have he : A.germ U x h ≫ colimit.desc _ e.cocone = e.map U h :=
    colimit.ι_desc e.cocone (op ⟨U,h⟩)
  rw [← he,ConcreteCategory.comp_apply]
  rfl

end Node

end
end ConjectureE.GeometricCohomology
