import ConjectureE.GeometricCohomology.StalkInterpolation

/-! # Enlarging the graph at a new section -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Extension

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}
    {F G H : X.Sheaf (ModuleCat.{0} K)} {x : X} {V W : Opens X}

variable {E : Graph G H}

open scoped Classical

def adjoin (E : Graph G H) (s : sections G V) (t : sections H V) : Graph G H :=
  fun x => if hx : x ∈ V then E x ⊔ K ∙ (germ G hx s,germ H hx t) else E x

theorem le_adjoin (E : Graph G H) (s : sections G V) (t : sections H V) :
    E ≤ adjoin E s t := by
  intro x
  unfold adjoin
  split
  · exact le_sup_left
  · exact le_rfl

theorem mem_adjoin (E : Graph G H) (s : sections G V) (t : sections H V) (hx : x ∈ V) :
    (germ G hx s,germ H hx t) ∈ adjoin E s t x := by
  rw [adjoin,dif_pos hx]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

theorem Valid.vertical_adjoin (h : Valid E) (s : sections G V) (t : sections H V)
    (ht : ∀ x (hx : x ∈ V) (v : stalk H x), (germ G hx s,v) ∈ E x → germ H hx t = v)
    {v : stalk H x} (hv : (0,v) ∈ adjoin E s t x) : v = 0 := by
  by_cases hx : x ∈ V
  · rw [adjoin,dif_pos hx] at hv
    obtain ⟨⟨u,w⟩,huw,p,hp,he⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hp
    have hu : u + a • germ G hx s = 0 := congrArg Prod.fst he
    have hw : w + a • germ H hx t = v := congrArg Prod.snd he
    by_cases ha : a = 0
    · rw [ha,zero_smul,add_zero] at hu hw
      subst u v
      exact h.vertical huw
    have hs : (germ G hx s,a⁻¹ • (-w)) ∈ E x := by
      have hg := (E x).smul_mem a⁻¹ ((E x).neg_mem huw)
      change (a⁻¹ • (-u),a⁻¹ • (-w)) ∈ E x at hg
      rwa [(inv_smul_eq_iff₀ ha).mpr (neg_eq_of_add_eq_zero_right hu)] at hg
    rw [← hw,ht x hx _ hs,smul_inv_smul₀ ha,add_neg_cancel]
  · rw [adjoin,dif_neg hx] at hv
    exact h.vertical hv

theorem Valid.adjoin_valid (h : Valid E) (s : sections G V) (t : sections H V)
    (ht : ∀ x (hx : x ∈ V) (v : stalk H x), (germ G hx s,v) ∈ E x → germ H hx t = v) :
    Valid (adjoin E s t) := by
  refine ⟨fun h' => h.vertical_adjoin s t ht h',?_⟩
  intro x u v hv
  by_cases hx : x ∈ V
  · rw [adjoin,dif_pos hx] at hv
    obtain ⟨⟨w,z⟩,hwz,p,hp,he⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hp
    obtain ⟨W,hw,r,q,hr,hq,hrq⟩ := h.lift hwz
    let i : W ⊓ V ≤ W := inf_le_left
    let j : W ⊓ V ≤ V := inf_le_right
    refine ⟨W ⊓ V,⟨hw,hx⟩,res G i r + a • res G j s,res H i q + a • res H j t,?_,?_,?_⟩
    · rw [map_add,map_smul,germ_res,germ_res,hr]
      exact congrArg Prod.fst he
    · rw [map_add,map_smul,germ_res,germ_res,hq]
      exact congrArg Prod.snd he
    · intro y hy
      rw [map_add,map_smul,germ_res,germ_res,map_add,map_smul,germ_res,germ_res]
      exact (adjoin E s t y).add_mem (le_adjoin E s t y (hrq y (i hy)))
        ((adjoin E s t y).smul_mem a (mem_adjoin _ _ _ (j hy)))
  · rw [adjoin,dif_neg hx] at hv
    obtain ⟨W,hw,r,q,hr,hq,hrq⟩ := h.lift hv
    exact ⟨W,hw,r,q,hr,hq,fun y hy => le_adjoin E s t y (hrq y hy)⟩

theorem extends_sections (h : Maximal Valid E) (hi : Interpolates H) (s : sections G V) :
    ∃ t : sections H V, ∀ x (hx : x ∈ V), (germ G hx s,germ H hx t) ∈ E x := by
  obtain ⟨t,ht⟩ := h.1.match_section hi s
  have he := h.2 (h.1.adjoin_valid s t ht) (le_adjoin E s t)
  exact ⟨t,fun x hx => he x (mem_adjoin _ _ _ hx)⟩

end Node.Extension

end
end ConjectureE.GeometricCohomology
