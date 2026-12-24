import ConjectureE.GeometricCohomology.SingularPurityGraph

/-! # Local extension through cochain terms with supports -/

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

theorem graph_valid (i : F ⟶ G) (q : F ⟶ H)
    (h : ∀ (V : Opens X) (u : sections F V), u ∈ Relative F U V →
      atOpen i V u = 0 → atOpen q V u = 0) : Valid (graph U i q) := by
  constructor
  · rintro x v ⟨V,hx,u,hu,he⟩
    have hg : Extension.germ G hx (atOpen i V u) = Extension.germ G hx 0 :=
      (congrArg Prod.fst he).trans (map_zero _).symm
    obtain ⟨W,hw,l,r,hl⟩ := G.presheaf.germ_eq x hx hx _ _ hg
    have hz : atOpen i W (Extension.res F l.le u) = 0 := by
      rw [← natural]
      exact hl.trans (map_zero _)
    have hq := h W _ (relative_res l.le hu) hz
    rw [← natural] at hq
    refine (congrArg Prod.snd he).symm.trans ?_
    exact (Extension.germ_res l.le hw (atOpen q V u)).symm.trans
      ((congrArg (Extension.germ H hw) hq).trans (map_zero _))
  rintro x _ _ ⟨V,hx,u,hu,he⟩
  exact ⟨V,hx,_,_,congrArg Prod.fst he,congrArg Prod.snd he,fun y hy => ⟨V,hy,u,hu,rfl⟩⟩

theorem relative_extension (i : F ⟶ G) (q : F ⟶ H) (hi : Interpolates H)
    (h : ∀ (V : Opens X) (u : sections F V), u ∈ Relative F U V →
      atOpen i V u = 0 → atOpen q V u = 0) :
    ∃ a : G ⟶ H, ∀ (V : Opens X) (u : sections F V), u ∈ Relative F U V →
      atOpen a V (atOpen i V u) = atOpen q V u := by
  obtain ⟨E,hE,hm⟩ := (graph_valid i q h).maximal
  refine ⟨morphism hm hi,?_⟩
  intro V u hu
  apply section_ext H V
  intro x hx
  apply hm.1.unique (graph_extend hm hi (atOpen i V u) hx)
  exact hE x ⟨V,hx,u,hu,rfl⟩

end Node.Purity

end
end ConjectureE.GeometricCohomology
