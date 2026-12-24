import ConjectureE.BrauerGeometry.ProductPairs

/-! # Cohomology of finite powers in low degrees -/

open CategoryTheory TopologicalSpace Topology Filter
namespace ConjectureE.BrauerGeometry.Ordered.Topological
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.BundleLeray
open Direct Cohomology Excision
open Subdivision hiding sub
open scoped Simplicial
open Lefschetz.Support (sub emb range_sub cut_sub Vanishes vanishes_iff)
open CategoryTheory.Limits AlgebraicTopology
attribute [local instance high] Submodule.module Submodule.Quotient.module

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {s : B ⟶ X}
    {K : Type} [CommRing K] {n r : ℕ}

variable {ι : Type}

abbrev power (ι : Type) (X : TopCat.{0}) := TopCat.of (ι → X)

abbrev proj (X : TopCat.{0}) (j : ι) : power ι X ⟶ X :=
  TopCat.ofHom ⟨fun z => z j,continuous_apply j⟩

variable [DecidableEq ι] (x : X)

def line (i : ι) : X ⟶ power ι X :=
  TopCat.ofHom ⟨fun a j => if j = i then a else x,continuous_pi fun j => by
    by_cases hj : j = i
    · simp [hj]; exact continuous_id
    simp [hj,continuous_const]⟩

def keep (S : Finset ι) : power ι X ⟶ power ι X :=
  TopCat.ofHom ⟨fun a j => if j ∈ S then a j else x,continuous_pi fun j => by
    by_cases hj : j ∈ S
    · simp [hj,continuous_apply]
    simp [hj,continuous_const]⟩

def append (S : Finset ι) (i : ι) : pair (power ι X) X ⟶ power ι X :=
  TopCat.ofHom ⟨fun v j => if j = i then v.2 else if j ∈ S then v.1 j else x,
    continuous_pi fun j => by
      by_cases hj : j = i
      · simp [hj,continuous_snd]
      by_cases hs : j ∈ S
      · simpa only [if_neg hj,if_pos hs] using (continuous_apply j).comp
          (continuous_fst : Continuous (Prod.fst : power ι X × X → power ι X))
      simp [hj,hs,continuous_const]⟩

theorem append_graph (S : Finset ι) (i : ι) :
    graph (proj X i) ≫ append x S i = keep x (insert i S) := by
  apply TopCat.ext
  intro a
  funext j
  change (if j = i then a i else if j ∈ S then a j else x) =
    (if j ∈ insert i S then a j else x)
  by_cases hj : j = i
  · subst j
    simp
  simp [hj]

theorem append_horiz (S : Finset ι) (i : ι) (hi : i ∉ S) :
    horiz (power ι X) x ≫ append x S i = keep x S := by
  apply TopCat.ext
  intro a
  funext j
  change (if j = i then x else if j ∈ S then a j else x) = _
  by_cases hj : j = i
  · subst j
    rw [if_pos rfl]
    exact (if_neg hi).symm
  rw [if_neg hj]
  rfl

theorem append_vert (S : Finset ι) (i : ι) :
    vert (X := power ι X) (fun _ => x) X ≫ append x S i = line x i := by
  apply TopCat.ext
  intro a
  funext j
  change (if j = i then a else if j ∈ S then x else x) = _
  rw [ite_self]
  rfl

theorem keep_all [Fintype ι] : keep x (Finset.univ : Finset ι) = 𝟙 _ := by
  apply TopCat.ext
  intro a
  funext j
  exact if_pos (Finset.mem_univ _)

theorem keep_empty : keep x (∅ : Finset ι) = Cohomology.constant (power ι X) (fun _ => x) := by
  apply TopCat.ext
  intro a
  funext j
  change (if j ∈ (∅ : Finset ι) then a j else x) = x
  exact if_neg (Finset.notMem_empty j)

theorem keep_sum [PathConnectedSpace X] [StronglyLocallyContractibleSpace (ι → X)]
    [PathConnectedSpace (ι → X)]
    (hz : Subsingleton (Singular X K 1)) (hr : 0 < r) (hr' : r ≤ 2)
    (u : Singular (power ι X) K r) (S : Finset ι) :
    restrict (keep x S) K r u = ∑ i ∈ S, restrict (proj X i) K r (restrict (line x i) K r u) := by
  haveI : PathConnectedSpace (power ι X) := inferInstanceAs (PathConnectedSpace (ι → X))
  induction S using Finset.induction_on with
  | empty =>
    rw [keep_empty,Finset.sum_empty]
    cases r with
    | zero => omega
    | succ r => exact constant_zero ..
  | @insert i S hi ih =>
    have H := graph_decomposition (X := power ι X) (fun _ => x) x hz hr hr' u
      (proj X i) (append x S i)
    rw [append_graph,append_horiz x S i hi,append_vert,ih,add_comm] at H
    rw [Finset.sum_insert hi]
    exact H

theorem line_sum [Fintype ι] [Nonempty X] (hr : 0 < r)
    (u : ι → Singular X K r) (i : ι) :
    restrict (line x i) K r (∑ j, restrict (proj X j) K r (u j)) = u i := by
  rw [map_sum,Finset.sum_eq_single i]
  · have H : line x i ≫ proj X i = 𝟙 X := TopCat.ext fun z => by
      change (if i = i then z else x) = z
      exact if_pos rfl
    rw [← restrict_comp,H,restrict_id]
  · intro j _ hj
    have H : line x i ≫ proj X j = Cohomology.constant X x := TopCat.ext fun z => by
      change (if j = i then z else x) = x
      exact if_neg hj
    rw [← restrict_comp,H]
    cases r with
    | zero => omega
    | succ r => exact constant_zero ..
  exact fun h => (h (Finset.mem_univ _)).elim

omit [DecidableEq ι] in
theorem sum_bijective [Fintype ι] [PathConnectedSpace X]
    [StronglyLocallyContractibleSpace (ι → X)] [PathConnectedSpace (ι → X)]
    (hz : Subsingleton (Singular X K 1)) (hr : 0 < r) (hr' : r ≤ 2) :
    Function.Bijective (fun u : ι → Singular X K r =>
      ∑ i, restrict (proj X i) K r (u i)) := by
  classical
  let x := Classical.arbitrary X
  constructor
  · intro a b h
    funext i
    exact (line_sum x hr a i).symm.trans
      ((congrArg (restrict (line x i) K r) h).trans (line_sum x hr b i))
  intro u
  refine ⟨fun i => restrict (line x i) K r u,?_⟩
  have H := keep_sum x hz hr hr' u Finset.univ
  rw [keep_all,restrict_id] at H
  exact H.symm

end
end ConjectureE.BrauerGeometry.Ordered.Topological
