import ConjectureE.GeometricCohomology.HemisphereCycle

/-! # Excisive open pairs as subspaces -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Excision

open CategoryTheory AlgebraicTopology

open scoped Simplicial
open Cohomology Subdivision

variable {K : Type} [CommRing K] {E : Type} [TopologicalSpace E]

abbrev space (S : Set E) := TopCat.of S

variable {U V W S : Set E}

def incl (h : U ⊆ S) : space U ⟶ space S :=
  TopCat.ofHom ⟨Set.inclusion h,continuous_subtype_val.subtype_mk _⟩

theorem incl_emb (h : U ⊆ S) : Topology.IsEmbedding (incl h) :=
  Topology.IsEmbedding.of_comp (incl h).hom.continuous
    (continuous_subtype_val (p := (· ∈ S))) Topology.IsEmbedding.subtypeVal

theorem incl_mem (h : U ⊆ S) (x : S) : x ∈ Set.range (incl h) ↔ x.val ∈ U := by
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x.val,hx⟩,rfl⟩

theorem incl_open (h : U ⊆ S) (hu : IsOpen U) : Topology.IsOpenEmbedding (incl h) :=
  ⟨incl_emb h,by
    rw [show Set.range (incl h) = (Subtype.val : S → E) ⁻¹' U from Set.ext (incl_mem h)]
    exact hu.preimage continuous_subtype_val⟩

structure Cover (S U V W : Set E) : Prop where
  left : IsOpen U
  right : IsOpen V
  union : ∀ x, x ∈ S ↔ x ∈ U ∨ x ∈ V
  inter : ∀ x, x ∈ W ↔ x ∈ U ∧ x ∈ V

namespace Cover

variable (q : Cover S U V W)
include q

theorem i : U ⊆ S := fun x hx => (q.union x).mpr (.inl hx)

theorem f : V ⊆ S := fun x hx => (q.union x).mpr (.inr hx)

theorem k : W ⊆ U := fun x hx => ((q.inter x).mp hx).1

theorem j : W ⊆ V := fun x hx => ((q.inter x).mp hx).2

theorem comm : incl q.k ≫ incl q.i = incl q.j ≫ incl q.f := rfl

theorem square : Square (incl q.i) (incl q.j) (incl q.f) where
  emb := incl_emb _
  maps b := (incl_mem q.i _).mpr (q.k b.property)
  left := (incl_open _ q.left).isOpen_range
  right := incl_open _ q.right
  sub := incl_emb _
  inter y h := (incl_mem q.j y).mpr ((q.inter y.val).mpr
    ⟨(incl_mem q.i _).mp h,y.property⟩)
  cover x := ((q.union _).mp x.property).imp ((incl_mem q.i x).mpr) ((incl_mem q.f x).mpr)

end Cover

end Node.Excision

end
end ConjectureE.GeometricCohomology
