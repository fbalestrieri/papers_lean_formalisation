import ConjectureE.GeometricCohomology.LerayNormalize

/-! # Extension of sheaf morphisms from relative sections -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Purity

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}
    {F G H : X.Sheaf (ModuleCat.{0} K)} {x : X} {V W : Opens X}

open Cohomology Excision SingularSheaf
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

variable {a b c : ℕ}

open Extension Leray
variable {U T : Opens X}

/-- Sections vanishing on the part over U. -/
def Relative (F : X.Sheaf (ModuleCat.{0} K)) (U V : Opens X) :
    Submodule K (sections F V) :=
  LinearMap.ker (Extension.res F (show V ⊓ U ≤ V from inf_le_left))

theorem relative_iff (u : sections F V) : u ∈ Relative F U V ↔
    ∀ x (hx : x ∈ V), x ∈ U → Extension.germ F hx u = 0 := by
  constructor
  · intro hu x hx h
    have he : Extension.res F (show V ⊓ U ≤ V from inf_le_left) u = 0 := hu
    exact (Extension.germ_res (show V ⊓ U ≤ V from inf_le_left) ⟨hx,h⟩ u).symm.trans
      ((congrArg (Extension.germ F (show x ∈ V ⊓ U from ⟨hx,h⟩)) he).trans (map_zero _))
  intro h
  apply LinearMap.mem_ker.mpr
  apply section_ext F (V ⊓ U)
  intro x hx
  change Extension.germ F hx (Extension.res F _ u) = Extension.germ F hx 0
  rw [Extension.germ_res,map_zero]
  exact h _ _ hx.2

theorem relative_res (i : W ≤ V) {u : sections F V} (hu : u ∈ Relative F U V) :
    Extension.res F i u ∈ Relative F U W := by
  apply (relative_iff _).mpr
  intro x hx h
  rw [Extension.germ_res]
  exact (relative_iff _).mp hu x _ h

theorem relative_map (a : F ⟶ G) {u : sections F V} (hu : u ∈ Relative F U V) :
    a.hom.app (op V) u ∈ Relative G U V := by
  apply (relative_iff _).mpr
  intro x hx h
  exact (stalkFunctor_map_germ_apply V x hx a.hom u).symm.trans (by
    change (stalkMap a x).hom (Extension.germ F hx u) = 0
    rw [(relative_iff _).mp hu x hx h,map_zero])

/-- Graph of a morphism prescribed only on local sections with support
in the fixed closed complement. -/
def graph (U : Opens X) (i : F ⟶ G) (q : F ⟶ H) : Graph G H := fun x =>
  { carrier := {p | ∃ (V : Opens X) (hx : x ∈ V) (u : sections F V),
      u ∈ Relative F U V ∧
        (Extension.germ G hx (i.hom.app (op V) u),Extension.germ H hx (q.hom.app (op V) u)) = p}
    zero_mem' := by
      refine ⟨⊤,True.intro,0,(Relative F U ⊤).zero_mem,?_⟩
      simp only [map_zero,Prod.mk_zero_zero]
    add_mem' := by
      rintro _ _ ⟨V,hv,u,hu,rfl⟩ ⟨W,hw,v,hv',rfl⟩
      let l : V ⊓ W ≤ V := inf_le_left
      let r : V ⊓ W ≤ W := inf_le_right
      refine ⟨V ⊓ W,⟨hv,hw⟩,_,(Relative F U _).add_mem (relative_res l hu)
        (relative_res r hv'),?_⟩
      have rule {A : X.Sheaf (ModuleCat.{0} K)} (a : F ⟶ A) (h : x ∈ V ⊓ W) :
          Extension.germ A h (a.hom.app (op (V ⊓ W))
            (Extension.res F l u + Extension.res F r v)) =
          Extension.germ A hv (a.hom.app (op V) u) + Extension.germ A hw (a.hom.app (op W) v) := by
        rw [map_add,map_add]
        change Extension.germ A h (atOpen a _ _) + Extension.germ A h (atOpen a _ _) = _
        rw [← natural,← natural,Extension.germ_res,Extension.germ_res]
      exact Prod.ext (rule i _) (rule q _)
    smul_mem' := by
      rintro c _ ⟨V,hv,u,hu,rfl⟩
      refine ⟨V,hv,c • u,(Relative F U V).smul_mem _ hu,?_⟩
      simp only [map_smul]
      rfl }

end Node.Purity

end
end ConjectureE.GeometricCohomology
