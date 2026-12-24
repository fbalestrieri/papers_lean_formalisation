import ConjectureE.GeometricCohomology.RelativePull

/-! # Cochains on an excisive square -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Excision

open CategoryTheory AlgebraicTopology

open scoped Simplicial
open Cohomology Subdivision
variable {K : Type} [CommRing K] {n : ℕ}
    {X Y Z A B C : TopCat.{0}}
    {i : A ⟶ X} {j : B ⟶ Y} {f : Y ⟶ X}

/-- The subspaces A and Y form an open cover of X and B is their
intersection inside Y. -/
structure Square (i : A ⟶ X) (j : B ⟶ Y) (f : Y ⟶ X) : Prop extends Pair i j f where
  left : IsOpen (Set.range i)
  right : Topology.IsOpenEmbedding f
  sub : Topology.IsEmbedding j
  inter : ∀ y, f y ∈ Set.range i → y ∈ Set.range j
  cover : ∀ x : X, x ∈ Set.range i ∨ x ∈ Set.range f

namespace Square

variable (q : Square i j f)
include q

theorem covers : Covers ({Set.range i,Set.range f} : Set (Set X)) := by
  constructor
  · intro U hU
    rcases hU with rfl | hU
    · exact q.left
    obtain rfl := Set.mem_singleton_iff.mp hU
    exact q.right.isOpen_range
  · intro x
    rcases q.cover x with hx|hx
    · exact ⟨_,Set.mem_insert _ _,hx⟩
    · exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_singleton _),hx⟩

theorem negligible_iff (u : SC X K n) :
    Negligible {Set.range i,Set.range f} u ↔ cut i K n u = 0 ∧ cut f K n u = 0 := by
  rw [cut_zero_iff q.emb,cut_zero_iff q.right.isEmbedding]
  constructor
  · intro h
    exact ⟨fun σ hσ => h σ ⟨_,Set.mem_insert _ _,hσ⟩,
      fun σ hσ => h σ ⟨_,Set.mem_insert_of_mem _ (Set.mem_singleton _),hσ⟩⟩
  · rintro ⟨hi,hf⟩ σ ⟨U,hU,hσ⟩
    rcases hU with rfl|hU
    · exact hi σ hσ
    obtain rfl := Set.mem_singleton_iff.mp hU
    exact hf σ hσ

theorem primitive {u : SC X K (n+1)} (hd : deriv u = 0)
    (hi : cut i K _ u = 0) (hf : cut f K _ u = 0) :
    ∃ v : SC X K n, cut i K _ v = 0 ∧ cut f K _ v = 0 ∧ deriv v = u := by
  obtain ⟨v,hv,he⟩ := ((q.negligible_iff u).mpr ⟨hi,hf⟩).exact q.covers hd
  exact ⟨v,((q.negligible_iff v).mp hv).1,((q.negligible_iff v).mp hv).2,he⟩

/-- Extend a relative cochain from (Y,B) to (X,A), by setting it to
zero on simplices not contained in Y. -/
theorem extend {u : SC Y K n} (hu : cut j K n u = 0) :
    ∃ v : SC X K n, cut i K n v = 0 ∧ cut f K n v = u := by
  classical
  let a : (Sing X) _⦋n⦌ → K := fun σ =>
    if h : σ ∈ Set.range (image (n := n) f) then
      u (simplex (Sing Y) h.choose) else 0
  refine ⟨assign (Sing X) a,(cut_zero_iff q.emb _).mpr ?_,simplex_ext (P := Sing Y) ?_⟩
  · intro σ hσ
    refine (assign_simplex (Sing X) a σ).trans ?_
    dsimp [a]
    split
    · rename_i h
      apply (cut_zero_iff q.sub u).mp hu
      intro t
      apply q.inter
      rw [← image_apply,h.choose_spec]
      exact hσ t
    · rfl
  · intro τ
    have e : image f τ ∈ Set.range (image (n := n) f) := ⟨τ,rfl⟩
    refine (cut_apply f _ τ).trans ((assign_simplex (Sing X) a _).trans ?_)
    dsimp [a]
    rw [dif_pos e,image_injective q.right.injective e.choose_spec]
    rfl

end Square

end Node.Excision

end
end ConjectureE.GeometricCohomology
