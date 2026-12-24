import ConjectureE.ComparisonTheory.GodementSequence
import Mathlib.Algebra.BigOperators.Pi

/-! # Locally finite partitions and acyclicity of fine sheaves -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

universe u v w
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace System

variable {A B C : System.{u} X} {A' B' C' : System.{v} Y}
    {f : Y → X} {g : Z → Y}
/-- A locally finite partition of the identity on the stalks, subordinate to
a neighbourhood cover. Its components need only be additive. -/
structure Partition (A : System X) (U : X → Set X) where
  e : X → Hom A A id
  off (i x : X) : x ∉ U i → ∀ᶠ y in 𝓝 x, ∀ v, (e i).app y v = 0
  finite (x : X) : ∃ I : Finset X, ∀ᶠ y in 𝓝 x,
    (∀ i ∉ I, ∀ v, (e i).app y v = 0) ∧ (∀ v, ∑ i ∈ I, (e i).app y v = v)

def Fine (A : System X) :=
  ∀ (U : X → Set X), (∀ x, U x ∈ 𝓝 x) → Nonempty (Partition A U)

namespace Partition

variable {U : X → Set X} (P : Partition A U)

/-- Partitions act on every iterated cokernel. -/
def shift : Partition A.shift U where
  e i := (P.e i).shift continuous_id
  off := by
    intro i x hx
    filter_upwards [eventually_eventually_nhds.mpr (P.off i x hx)] with y hy
    intro v
    obtain ⟨s,rfl⟩ := A.residue_surjective y v
    apply (residue_zero y ((P.e i).raw s)).mpr
    apply A.local_mem y (A.regular y).zero_mem
    filter_upwards [hy] with z hz using (hz (s z)).symm
  finite := by
    intro x
    obtain ⟨I,hI⟩ := P.finite x
    refine ⟨I,?_⟩
    filter_upwards [eventually_eventually_nhds.mpr hI] with y hy
    constructor
    · intro i hi v
      obtain ⟨s,rfl⟩ := A.residue_surjective y v
      apply (residue_zero y ((P.e i).raw s)).mpr
      apply A.local_mem y (A.regular y).zero_mem
      filter_upwards [hy] with z hz using (hz.1 i hi (s z)).symm
    · intro v
      obtain ⟨s,rfl⟩ := A.residue_surjective y v
      change ∑ i ∈ I, A.residue y ((P.e i).raw s) = A.residue y s
      rw [← map_sum,← sub_eq_zero,← map_sub,residue_zero]
      apply A.local_mem y (A.regular y).zero_mem
      filter_upwards [hy] with z hz
      rw [Pi.sub_apply,Finset.sum_apply]
      exact (sub_eq_zero.mpr (hz.2 (s z))).symm

def assemble (u : X → A.Raw) : A.Raw :=
  fun x => ∑ i ∈ (P.finite x).choose, (P.e i).raw (u i) x

theorem finite_sum (u : X → A.Raw) (x : X) {I : Finset X}
    (hI : ∀ i ∉ I, ∀ v, (P.e i).app x v = 0) :
    P.assemble u x = ∑ i ∈ I, (P.e i).raw (u i) x := by
  classical
  let J := (P.finite x).choose
  have hJ : ∀ i ∉ J, ∀ v, (P.e i).app x v = 0 := (P.finite x).choose_spec.self_of_nhds.1
  refine Eq.trans (Finset.sum_subset (s₁ := J) (s₂ := I ∪ J) Finset.subset_union_right
    (fun i _ hi => hJ i hi (u i x))) ?_
  exact (Finset.sum_subset Finset.subset_union_left (fun i _ hi => hI i hi (u i x))).symm

theorem residue_sum (u : X → A.Raw) (x : X) :
    A.residue x (P.assemble u) =
      ∑ i ∈ (P.finite x).choose, ((P.e i).shift continuous_id).app x (A.residue x (u i)) := by
  let I := (P.finite x).choose
  change _ = ∑ i ∈ I, A.residue x ((P.e i).raw (u i))
  rw [← map_sum,← sub_eq_zero,← map_sub,residue_zero]
  apply A.local_mem x (A.regular x).zero_mem
  filter_upwards [(P.finite x).choose_spec] with y hy
  rw [Pi.sub_apply,Finset.sum_apply,P.finite_sum u y hy.1,sub_self]
  rfl
theorem total_shift (x : X) (v : A.shift.G x) :
    ∑ i ∈ (P.finite x).choose, ((P.e i).shift continuous_id).app x v = v := by
  obtain ⟨s,rfl⟩ := A.residue_surjective x v
  let I := (P.finite x).choose
  change ∑ i ∈ I, A.residue x ((P.e i).raw s) = A.residue x s
  rw [← map_sum,← sub_eq_zero,← map_sub,residue_zero]
  apply A.local_mem x (A.regular x).zero_mem
  filter_upwards [(P.finite x).choose_spec] with y hy
  rw [Pi.sub_apply,Finset.sum_apply]
  exact (sub_eq_zero.mpr (hy.2 (s y))).symm

end Partition

theorem Fine.shift (h : A.Fine) : A.shift.Fine := by
  intro U hu
  obtain ⟨P⟩ := h U hu
  exact ⟨P.shift⟩

theorem Fine.iter (h : A.Fine) (n : ℕ) : (A.iter n).Fine := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.shift

theorem Fine.lift (h : A.Fine) (s : A.shift.sections) : ∃ t, A.border t = s := by
  choose u hu using local_border s
  let U := fun i => {x | (A.border (u i)).val x = s.val x}
  obtain ⟨P⟩ := h U hu
  refine ⟨P.assemble u,Subtype.ext (funext fun x => ?_)⟩
  refine (P.residue_sum u x).trans (Eq.trans ?_ (P.total_shift x (s.val x)))
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x ∈ U i
  · exact congrArg (((P.e i).shift continuous_id).app x) hx
  · exact ((P.shift.off i x hx).self_of_nhds _).trans ((P.shift.off i x hx).self_of_nhds _).symm

theorem Fine.zero (h : A.Fine) (n : ℕ) (x : A.H (n+1)) : x = 0 := by
  obtain ⟨s,rfl⟩ := A.cls_surj _ x
  exact (A.cls_zero_succ n s).mpr ((h.iter n).lift s)

end System

end Godement

end
end ConjectureE.GeometricCohomology
