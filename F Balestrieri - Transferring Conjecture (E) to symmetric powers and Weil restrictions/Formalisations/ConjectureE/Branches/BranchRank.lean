import ConjectureE.Disc.GenericDisc
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.LocalRing.Length

/-! # The combined image of a collection of distinct branches

A finite family of surjections C → B separated in the generic fibre
has joint image of full rank in Bⁿ. No disjointness of the special
fibres is required.
-/

open Module
namespace ConjectureE.Branches
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {R C B ι : Type} [CommRing R] [CommRing C] [CommRing B]
    [Algebra R C] [Algebra R B] (f : ι → C →ₐ[R] B)

abbrev joint : C →ₐ[R] (ι → B) := Pi.algHom R (fun _ => B) f

def Separated : Prop := ∀ i j, i ≠ j → ∃ x, f i x ≠ 0 ∧ f j x = 0

variable [Fintype ι] [IsDomain B]

theorem isolate (sep : Separated f) (i : ι) :
    ∃ c : C, f i c ≠ 0 ∧ ∀ j, i ≠ j → f j c = 0 := by
  classical
  have ex (j) : ∃ c, f i c ≠ 0 ∧ (i ≠ j → f j c = 0) := by
    by_cases h : i = j
    · exact ⟨1,by simp,fun ne => (ne h).elim⟩
    obtain ⟨c,hc,e⟩ := sep i j h
    exact ⟨c,hc,fun _ => e⟩
  choose c hn he using ex
  refine ⟨∏ j, c j, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)
  · intro j hij
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (he j hij)

theorem conductor (sep : Separated f) (onto : ∀ i, Function.Surjective (f i)) :
    ∃ d : ι → B, (∀ i, d i ≠ 0) ∧ ∀ b : ι → B, d * b ∈ (joint f).range := by
  classical
  choose c hn he using isolate f sep
  refine ⟨fun i => f i (c i), hn, fun b => ?_⟩
  choose x hx using fun i => onto i (b i)
  refine ⟨∑ i, c i * x i, ?_⟩
  funext j
  change f j _ = f j (c j) * b j
  rw [map_sum, Finset.sum_eq_single j, map_mul, hx]
  · intro i _ ne
    rw [map_mul, he i j ne, zero_mul]
  · simp

theorem full_rank (sep : Separated f) (onto : ∀ i, Function.Surjective (f i))
    [IsDomain R] [Module.Finite R C] [Free R B] [Module.Finite R B] :
    finrank R (joint f).range = Fintype.card ι * finrank R B := by
  obtain ⟨d,hd,h⟩ := conductor f sep onto
  let a : (ι → B) →ₗ[R] (joint f).range :=
    (LinearMap.mulLeft R d).codRestrict (joint f).range.toSubmodule h
  have inj : Function.Injective a := by
    intro x y he
    have e : d * x = d * y := congrArg Subtype.val he
    exact funext fun i => mul_left_cancel₀ (hd i) (congrFun e i)
  haveI : Module.Finite R (joint f).range :=
    Module.Finite.of_surjective (joint f).rangeRestrict.toLinearMap (joint f).rangeRestrict_surjective
  have eq : finrank R (ι → B) = Fintype.card ι * finrank R B := by
    rw [finrank_pi_fintype]
    simp
  rw [← eq]
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective
    (f := (joint f).range.val.toLinearMap) Subtype.val_injective)
    (LinearMap.finrank_le_finrank_of_injective inj)

omit [Fintype ι] [IsDomain B] in
theorem finite [Module.Finite R C] : Module.Finite R (joint f).range :=
  Module.Finite.of_surjective (joint f).rangeRestrict.toLinearMap (joint f).rangeRestrict_surjective

omit [Fintype ι] [IsDomain B] in
theorem free [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R C] [Free R B]
    [Module.Finite R B] : Free R (joint f).range := by
  haveI := finite f
  haveI : IsTorsionFree R (joint f).range :=
    inferInstanceAs (IsTorsionFree R (joint f).range.toSubmodule)
  exact Module.free_of_finite_type_torsion_free'

omit [IsDomain B] in
theorem joint_unit [Module.Finite R B] (c : C) (h : ∀ i, IsUnit (f i c)) :
    IsUnit ((joint f).rangeRestrict c) := by
  let T := (joint f).range
  haveI : Module.Finite T (ι → B) := Module.Finite.of_restrictScalars_finite R T _
  haveI : IsLocalHom (algebraMap T (ι → B)) := Algebra.IsIntegral.isLocalHom _ _
  apply isUnit_of_map_unit (algebraMap T (ι → B))
  refine IsUnit.of_mul_eq_one (fun i => ↑((h i).unit⁻¹)) ?_
  exact funext fun i => (h i).unit.mul_inv

end
end ConjectureE.Branches
