import ConjectureE.GeometricCohomology.DeRham.Local

/-! # Fine terms and gluing sections of the Godement quotient -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
namespace Local

variable {X Y Z : TopCat.{0}} {x y : X}

variable {A B C : Term X}

/-- Partitions of the identity by germ-preserving linear maps with
closed supports in a given open cover. -/
def Fine (A : Term X) :=
  ∀ (U : X → Opens X), (∀ x, x ∈ U x) →
    ∃ (I : Finset X) (p : X → A →ₗ[ℝ] A),
      (∀ i, LocalMap (p i)) ∧
      (∀ i, ∀ x ∉ U i, ∀ᶠ y in 𝓝 x, ∀ v, p i v ∈ A.van y) ∧
      (∀ i ∉ I, p i = 0) ∧
      ∀ v, ∑ i ∈ I, p i v = v

theorem Fine.unite (h : Fine A) (u : X → A) (hu : Zero (A := A.quot) u) :
    ∃ v : A, ∀ y, At y (u y) v := by
  have hex (x : X) : ∃ (v : A) (U : Opens X), x ∈ U ∧ ∀ y ∈ U, At y (u y) v := by
    obtain ⟨v,hv⟩ := (van_quot u).mp (hu x)
    obtain ⟨S,hS,oS,hx⟩ := eventually_nhds_iff.mp hv
    exact ⟨v,⟨S,oS⟩,hx,hS⟩
  choose v U hx hv using hex
  obtain ⟨I,p,hl,hs,_,hp⟩ := h U hx
  refine ⟨∑ i ∈ I, p i (v i),fun y => ?_⟩
  rw [At,← hp (u y),← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  by_cases hy : y ∈ U i
  · exact (hl i).at_eq (hv i y hy)
  exact (A.van y).sub_mem ((hs i y hy).self_of_nhds _) ((hs i y hy).self_of_nhds _)

theorem Fine.quot (h : Fine A) : Fine A.quot := by
  intro U hx
  obtain ⟨I,p,hl,hs,hz,hp⟩ := h U hx
  refine ⟨I,fun i => pointwise (p i),fun i => (hl i).pointwise,?_,?_,?_⟩
  · intro i x hxi
    filter_upwards [eventually_eventually_nhds.mpr (hs i x hxi)] with y hy
    intro u
    refine ⟨(0 : A),?_⟩
    filter_upwards [hy] with z hz
    exact (show At z (p i ((show X → A from u) z)) 0 by rw [At,sub_zero]; exact hz _)
  · intro i hi
    dsimp only
    rw [hz i hi]
    rfl
  · intro v
    change (∑ i ∈ I, fun x => p i ((show X → A from v) x)) = _
    funext x
    rw [Finset.sum_apply]
    exact hp _

def Term.prod (A B : Term X) : Term X where
  carrier := A × B
  van x := (A.van x).prod (B.van x)
  near := fun {_} {_} h => (A.near h.1).and (B.near h.2)

theorem Fine.prod (ha : Fine A) (hb : Fine B) : Fine (A.prod B) := by
  classical
  intro U hx
  obtain ⟨I,p,hl,hs,hz,hp⟩ := ha U hx
  obtain ⟨J,q,gl,gs,gz,gq⟩ := hb U hx
  refine ⟨I ∪ J,fun i => (p i).prodMap (q i),?_,?_,?_,?_⟩
  · intro i x u hu
    exact ⟨hl i x _ hu.1,gl i x _ hu.2⟩
  · intro i x h
    filter_upwards [hs i x h,gs i x h] with y hy hy'
    intro v
    exact ⟨hy _,hy' _⟩
  · intro i hi
    dsimp only
    rw [hz i (fun h => hi (Finset.mem_union.mpr (.inl h))),
      gz i (fun h => hi (Finset.mem_union.mpr (.inr h)))]
    rfl
  · intro v
    change (∑ i ∈ I ∪ J, (p i (show A × B from v).1, q i (show A × B from v).2)) = _
    apply Prod.ext
    · rw [Prod.fst_sum,← Finset.sum_subset Finset.subset_union_left, hp]
      intro i _ hi
      rw [hz i hi]
      rfl
    · rw [Prod.snd_sum,← Finset.sum_subset Finset.subset_union_right, gq]
      intro i _ hi
      rw [gz i hi]
      rfl

end Local
end DeRham

end
end ConjectureE.GeometricCohomology
