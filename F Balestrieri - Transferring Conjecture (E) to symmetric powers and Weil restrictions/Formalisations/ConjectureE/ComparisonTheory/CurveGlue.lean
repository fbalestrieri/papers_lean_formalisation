import ConjectureE.GeometricCohomology.Restriction.PrimitiveGluing

/-! # Extending a class across finitely many punctures -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision Lefschetz
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

variable {K : Type} [CommRing K] {n : ℕ} {X Y Z : TopCat.{0}}
    {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

variable {S U V W : Set E}

theorem glue_across (q : Cover S U V W) (a : Singular (space V) K n)
    (h : restrict (incl q.j) K n a = 0) :
    ∃ b : Singular (space S) K n, restrict (incl q.f) K n b = a := by
  obtain ⟨x,hx⟩ := (exact_restriction (f := Node.Cohomology.push (incl q.j))
    (K := K) (n := n) (cut_surjective _ K _) a).mp h
  obtain ⟨y,rfl⟩ := q.square.surjective K n x
  exact ⟨_,(q.square.toPair.forget_naturality y).symm.trans hx⟩

def embed (S : Set E) : space S ⟶ TopCat.of E :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

theorem glue_finite [T1Space E] (S : Set E) (hS : S.Finite)
    (a : Singular (space Sᶜ) K n)
    (h : ∀ x ∈ S, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ {V : Set E} (i : V ⊆ Sᶜ), V ⊆ U → restrict (incl i) K n a = 0) :
    ∃ b : Singular (TopCat.of E) K n, restrict (embed Sᶜ) K n b = a := by
  induction S,hS using Set.Finite.induction_on with
  | empty =>
    let f : TopCat.of E ⟶ space (∅ : Set E)ᶜ :=
      TopCat.ofHom ⟨fun z => ⟨z,fun h => h⟩,continuous_id.subtype_mk _⟩
    refine ⟨restrict f K n a,?_⟩
    rw [← restrict_comp,show embed (∅ : Set E)ᶜ ≫ f = 𝟙 _ from rfl,restrict_id]
  | @insert x S hx hS ih =>
    obtain ⟨U,hu,hx',hU⟩ := h x (Set.mem_insert _ _)
    let T := insert x S
    have q : Cover Sᶜ (U ∩ Sᶜ) Tᶜ (U ∩ Tᶜ) := by
      refine ⟨hu.inter hS.isClosed.isOpen_compl,(hS.insert x).isClosed.isOpen_compl,
        fun z => ?_,fun z => ?_⟩
      · by_cases e : z = x
        · subst z; simp [T,hx,hx']
        simp [T,e]
      simp only [Set.mem_inter_iff,Set.mem_compl_iff,T,Set.mem_insert_iff]
      tauto
    obtain ⟨c,hc⟩ := glue_across q a (hU _ Set.inter_subset_left)
    have H (z : E) (hz : z ∈ S) : ∃ U : Set E, IsOpen U ∧ z ∈ U ∧
        ∀ {V : Set E} (i : V ⊆ Sᶜ), V ⊆ U → restrict (incl i) K n c = 0 := by
      obtain ⟨W,hw,hz',hW⟩ := h z (Set.mem_insert_of_mem _ hz)
      refine ⟨W \ {x},hw.sdiff isClosed_singleton,⟨hz',fun e => hx (e ▸ hz)⟩,?_⟩
      intro V i hV
      have j : V ⊆ Tᶜ := fun t ht he =>
        (Set.mem_insert_iff.mp he).elim (hV ht).2 (i ht)
      rw [show incl i = incl j ≫ incl q.f from rfl,restrict_comp,hc]
      exact hW j (hV.trans Set.diff_subset)
    obtain ⟨b,hb⟩ := ih c H
    exact ⟨b,by rw [show embed Tᶜ = incl q.f ≫ embed Sᶜ from rfl,restrict_comp,hb,hc]⟩

theorem extend_finite [T1Space X] (j : Y ⟶ X) (hj : IsEmbedding j)
    (hf : (Set.range j)ᶜ.Finite)
    (a : Singular Y K n)
    (h : ∀ x ∉ Set.range j, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ {V : TopCat.{0}} (g : V ⟶ Y), (∀ v, j (g v) ∈ U) → restrict g K n a = 0) :
    ∃ b : Singular X K n, restrict j K n b = a := by
  let S := (Set.range j)ᶜ
  let e : Y ≅ space Sᶜ := TopCat.isoOfHomeo (hj.toHomeomorph.trans
    (Homeomorph.setCongr (compl_compl _).symm))
  have he : e.hom ≫ embed Sᶜ = j := rfl
  have he' : e.inv ≫ j = embed Sᶜ := by rw [← he,← Category.assoc,e.inv_hom_id,Category.id_comp]
  have H (x : X) (hx : x ∈ S) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ {V : Set X} (i : V ⊆ Sᶜ), V ⊆ U →
        restrict (incl i) K n (restrict e.inv K n a) = 0 := by
    obtain ⟨U,hu,hx',hU⟩ := h x hx
    refine ⟨U,hu,hx',?_⟩
    intro V i hV
    rw [← restrict_comp]
    refine hU _ fun v => ?_
    change (e.inv ≫ j) (incl i v) ∈ U
    rw [he']
    exact hV v.property
  obtain ⟨b,hb⟩ := glue_finite S hf (restrict e.inv K n a) H
  exact ⟨b,by rw [← he,restrict_comp,hb,← restrict_comp,e.hom_inv_id,restrict_id]⟩

end
end ConjectureE.ComparisonTheory.Curve
