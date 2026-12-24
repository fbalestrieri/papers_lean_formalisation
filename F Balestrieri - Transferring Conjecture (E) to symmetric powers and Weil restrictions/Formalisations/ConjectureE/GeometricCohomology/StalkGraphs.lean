import ConjectureE.GeometricCohomology.NodeStalk

/-! # Partial morphisms of sheaves of vector spaces -/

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

abbrev stalk (G : X.Sheaf (ModuleCat.{0} K)) (x : X) := ↥(G.presheaf.stalk x)
abbrev sections (G : X.Sheaf (ModuleCat.{0} K)) (V : Opens X) := ↥(G.presheaf.obj (op V))
abbrev germ {x : X} {V : Opens X} (G : X.Sheaf (ModuleCat.{0} K)) (hx : x ∈ V) :=
  (G.presheaf.germ V x hx).hom
abbrev res (G : X.Sheaf (ModuleCat.{0} K)) (i : W ≤ V) :=
  (G.presheaf.map (homOfLE i).op).hom

theorem germ_res (i : W ≤ V) (hx : x ∈ W) (s : sections G V) :
    germ G hx (res G i s) = germ G (i hx) s :=
  G.presheaf.germ_res_apply (homOfLE i) x hx s

/-- A graph of partial linear maps on the stalks. -/
abbrev Graph (G H : X.Sheaf (ModuleCat.{0} K)) :=
  ∀ x : X, Submodule K (stalk G x × stalk H x)

/-- A graph must be single valued, and every pair in the graph
must be representable by sections whose germs still belong to it. -/
structure Valid (E : Graph G H) : Prop where
  vertical : ∀ {x : X} {v : stalk H x}, (0,v) ∈ E x → v = 0
  lift : ∀ {x : X} {u : stalk G x} {v : stalk H x}, (u,v) ∈ E x →
    ∃ (V : Opens X) (hx : x ∈ V) (s : sections G V) (t : sections H V),
      germ G hx s = u ∧ germ H hx t = v ∧
        ∀ y (hy : y ∈ V), (germ G hy s,germ H hy t) ∈ E y

variable {E : Graph G H}

theorem Valid.unique (h : Valid E) {u : stalk G x} {v w : stalk H x}
    (hv : (u,v) ∈ E x) (hw : (u,w) ∈ E x) : v = w := by
  apply sub_eq_zero.mp
  apply h.vertical
  have he := (E x).sub_mem hv hw
  change (u-u,v-w) ∈ E x at he
  rwa [sub_self] at he

theorem Valid.maximal (h : Valid E) :
    ∃ M : Graph G H, E ≤ M ∧ Maximal Valid M := by
  apply zorn_le_nonempty₀ {R : Graph G H | Valid R} _ E h
  intro c hc chain d hd
  letI : Nonempty c := ⟨⟨d,hd⟩⟩
  let R : Graph G H := fun x => ⨆ e : c, e.val x
  have le (e : c) : e.val ≤ R := fun x => le_iSup (fun i : c => i.val x) e
  have mem (x : X) {p : stalk G x × stalk H x} : p ∈ R x → ∃ e : c, p ∈ e.val x := by
    apply (Submodule.mem_iSup_of_directed (fun e : c => e.val x) _).mp
    intro a b
    obtain ⟨e,he,ha,hb⟩ := chain.directedOn a.val a.property b.val b.property
    exact ⟨⟨e,he⟩,ha x,hb x⟩
  refine ⟨R,⟨?_,?_⟩,fun e he => le ⟨e,he⟩⟩
  · intro x v hv
    obtain ⟨e,he⟩ := mem x hv
    exact (show Valid e.val from hc e.property).vertical he
  · intro x u v hv
    obtain ⟨e,he⟩ := mem x hv
    obtain ⟨V,hx,s,t,hs,ht,hst⟩ := (show Valid e.val from hc e.property).lift he
    exact ⟨V,hx,s,t,hs,ht,fun y hy => le e y (hst y hy)⟩

end Node.Extension

end
end ConjectureE.GeometricCohomology
