import ConjectureE.GeometricCohomology.StalkGraphs

/-! # Extending a partial graph by a prescribed section -/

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

/-- Local families of germs over any open set can be interpolated by
a single global section. This is the form of flasqueness used here. -/
def Interpolates (H : X.Sheaf (ModuleCat.{0} K)) : Prop :=
  ∀ (S : Set X) (v : ∀ x ∈ S, stalk H x),
    (∀ x ∈ S, ∃ (V : Opens X) (_ : x ∈ V) (i : (V : Set X) ⊆ S)
      (s : sections H V), ∀ y (hy : y ∈ V), germ H hy s = v y (i hy)) →
    ∃ t : sections H ⊤, ∀ x (hx : x ∈ S), germ H (show x ∈ (⊤ : Opens X) from trivial) t = v x hx

def domain (E : Graph G H) (s : sections G V) : Set X :=
  {x | ∃ (hx : x ∈ V) (v : stalk H x), (germ G hx s,v) ∈ E x}

def value (E : Graph G H) (s : sections G V) (x : X) (hx : x ∈ domain E s) : stalk H x :=
  hx.choose_spec.choose

theorem mem_value (s : sections G V) (hx : x ∈ domain E s) (h : x ∈ V) :
    (germ G h s,value E s x hx) ∈ E x := hx.choose_spec.choose_spec

theorem Valid.local_value (h : Valid E) (s : sections G V) (hx : x ∈ domain E s) :
    ∃ (W : Opens X) (_ : x ∈ W) (i : (W : Set X) ⊆ domain E s) (t : sections H W),
      ∀ y (hy : y ∈ W), germ H hy t = value E s y (i hy) := by
  obtain ⟨P,hp,u,t,hu,_,hut⟩ := h.lift (mem_value s hx hx.choose)
  obtain ⟨W,hw,a,b,he⟩ := G.presheaf.germ_eq x hp hx.choose u s hu
  have he' (y : X) (hy : y ∈ W) : (germ G (b.le hy) s,germ H hy (res H a.le t)) ∈ E y := by
    have e : germ G (a.le hy) u = germ G (b.le hy) s :=
      (germ_res a.le hy u).symm.trans ((congrArg (germ G hy) he).trans (germ_res b.le hy s))
    rw [← e,germ_res]
    exact hut y (a.le hy)
  have i : (W : Set X) ⊆ domain E s := fun y hy => ⟨b.le hy,_,he' y hy⟩
  exact ⟨W,hw,i,res H a.le t,fun y hy => h.unique (he' y hy) (mem_value s (i hy) _)⟩

/-- A new section can be matched on the locus of germs where the
graph was already defined. -/
theorem Valid.match_section (h : Valid E) (hi : Interpolates H) (s : sections G V) :
    ∃ t : sections H V, ∀ x (hx : x ∈ V) (v : stalk H x),
      (germ G hx s,v) ∈ E x → germ H hx t = v := by
  obtain ⟨t,ht⟩ := hi (domain E s) (value E s) (fun _ hx => h.local_value s hx)
  refine ⟨res H le_top t,?_⟩
  intro x hx v hv
  have hx' : x ∈ domain E s := ⟨hx,v,hv⟩
  rw [germ_res,ht x hx']
  exact h.unique (mem_value s hx' hx) hv

end Node.Extension

end
end ConjectureE.GeometricCohomology
