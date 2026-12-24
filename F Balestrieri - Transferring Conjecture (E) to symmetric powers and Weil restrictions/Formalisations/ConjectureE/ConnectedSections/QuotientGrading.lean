import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The induced grading on a quotient by a homogeneous ideal -/

open DirectSum
namespace ConjectureE.ConnectedSections
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] {σ : Type} [SetLike σ R] [AddSubgroupClass σ R]
    (G : ℕ → σ) [GradedRing G] (I : Ideal R)

def grading (i : ℕ) : AddSubgroup (R ⧸ I) where
  carrier := Ideal.Quotient.mk I '' (G i : Set R)
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,add_mem hx hy,map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,neg_mem hx,map_neg _ _⟩
  zero_mem' := ⟨0,zero_mem _,map_zero _⟩

instance gradedMonoid : SetLike.GradedMonoid (grading G I) where
  one_mem := ⟨1,SetLike.one_mem_graded G,map_one _⟩
  mul_mem := by
    rintro _ _ _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,SetLike.mul_mem_graded hx hy,map_mul _ _ _⟩

def part (i : ℕ) : G i →+ grading G I i where
  toFun x := ⟨Ideal.Quotient.mk I x.val,⟨x.val,x.property,rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def decomp (h : I.IsHomogeneous G) : (R ⧸ I) →+ ⨁ i, grading G I i :=
  QuotientAddGroup.lift I.toAddSubgroup
    ((DirectSum.map (part G I)).comp (decomposeAddEquiv G).toAddMonoidHom) (by
      intro r hr
      change DirectSum.map (part G I) (decompose G r) = 0
      ext i
      rw [DirectSum.map_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i hr))

theorem decomp_mk (h : I.IsHomogeneous G) (r : R) :
    decomp G I h (Ideal.Quotient.mk I r) = DirectSum.map (part G I) (decompose G r) := rfl

theorem decomp_mk_homogeneous (h : I.IsHomogeneous G) {r : R} {n : ℕ} (hr : r ∈ G n) :
    decomp G I h (Ideal.Quotient.mk I r) =
      DirectSum.of (fun i => grading G I i) n (part G I n ⟨r,hr⟩) := by
  rw [decomp_mk,decompose_of_mem G hr,DirectSum.map_of]

@[implicit_reducible]
def gradedRing (h : I.IsHomogeneous G) : GradedRing (grading G I) where
  toDecomposition := DirectSum.Decomposition.ofAddHom _ (decomp G I h) (by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change DirectSum.coeAddMonoidHom (grading G I) (decomp G I h (Ideal.Quotient.mk I a)) =
      Ideal.Quotient.mk I a
    induction a using DirectSum.Decomposition.inductionOn G with
    | zero => simp
    | homogeneous x =>
      rw [decomp_mk_homogeneous G I h x.property,DirectSum.coeAddMonoidHom_of]
      rfl
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]) (by
    apply DirectSum.addHom_ext
    intro i y
    obtain ⟨y,⟨r,hr,rfl⟩⟩ := y
    rw [AddMonoidHom.comp_apply,DirectSum.coeAddMonoidHom_of]
    exact decomp_mk_homogeneous G I h hr)

def gradedQuotient : G →+*ᵍ grading G I :=
  ⟨Ideal.Quotient.mk I,fun {_ x} hx => ⟨x,hx,rfl⟩⟩

theorem homogeneous_map [GradedRing (grading G I)] {J : Ideal R} (hJ : J.IsHomogeneous G) :
    (J.map (Ideal.Quotient.mk I)).IsHomogeneous (grading G I) := by
  let K : HomogeneousIdeal G := ⟨J,hJ⟩
  exact (K.map (gradedQuotient G I)).2

end
end ConjectureE.ConnectedSections
