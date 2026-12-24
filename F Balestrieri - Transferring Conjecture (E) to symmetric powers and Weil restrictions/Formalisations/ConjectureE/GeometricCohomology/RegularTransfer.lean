import ConjectureE.GeometricCohomology.RegularChoice
import Mathlib.RingTheory.Regular.RegularSequence

/-! # Changing generators of a regular sequence -/

namespace ConjectureE.GeometricCohomology.Parameters
noncomputable section

open RingTheory.Sequence IsLocalRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {x y : R} {u v : List R}

/-- Rotate a sequence in the Jacobson radical before testing regularity. -/
theorem first_last [IsNoetherianRing R] [Module.Finite R M] (hx : x ∈ (⊥ : Ideal R).jacobson)
    (hu : ∀ a ∈ u, a ∈ (⊥ : Ideal R).jacobson) :
    IsWeaklyRegular M (x :: u) ↔ IsWeaklyRegular M u ∧
      IsSMulRegular (M ⧸ (Ideal.ofList u • ⊤ : Submodule R M)) x := by
  have e : (x :: u).Perm (u ++ [x]) := List.perm_append_comm (l₁ := [x])
  have h : ∀ a ∈ x :: u, a ∈ (Module.annihilator R M).jacobson := by
    intro a ha
    apply Ideal.jacobson_mono bot_le
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hx
    · exact hu a ha
  rw [← isWeaklyRegular_singleton_iff, ← isWeaklyRegular_append_iff]
  exact ⟨fun h₁ => h₁.of_perm_of_subset_jacobson_annihilator e h,
    fun h₁ => h₁.of_perm_of_subset_jacobson_annihilator e.symm
      fun a ha => h a (e.mem_iff.mpr ha)⟩

theorem kills_quotient (I : Ideal R) (M : Type) [AddCommGroup M] [Module R M] :
    I ⊔ Module.annihilator R M ≤ Module.annihilator R (M ⧸ (I • ⊤ : Submodule R M)) := by
  refine sup_le ?_ (LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _))
  intro a ha
  apply Module.mem_annihilator.mpr
  intro m
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ m
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.smul_mem_smul ha (show v ∈ (⊤ : Submodule R M) from trivial))

theorem regular_congr {z t : R} (h : z - t * x ∈ Module.annihilator R M)
    (hz : IsSMulRegular M z) : IsSMulRegular M x := by
  refine IsSMulRegular.of_mul (a := t) ?_
  have eq : ∀ m : M, z • m = (t * x) • m := fun m =>
    sub_eq_zero.mp (by rw [← sub_smul]; exact Module.mem_annihilator.mp h m)
  intro a b hab
  apply hz
  exact (eq a).trans (hab.trans (eq b).symm)

/-- A list of parameters in the Jacobson radical is weakly regular as
soon as its ideal contains a weakly regular sequence of the same length.
The extra annihilator permits induction without changing scalar rings. -/
theorem transfer [IsNoetherianRing R] [Algebra ℚ R] [Module.Finite R M]
    (hv : IsWeaklyRegular M v) (hu : Ideal.ofList u ≤ (⊥ : Ideal R).jacobson)
    (hj : Ideal.ofList v ≤ (⊥ : Ideal R).jacobson)
    (hlen : v.length = u.length)
    (hle : Ideal.ofList v ≤ Ideal.ofList u ⊔ Module.annihilator R M) :
    IsWeaklyRegular M u := by
  induction u generalizing M v with
  | nil => exact .nil R M
  | cons x u ih =>
    cases v with
    | nil => simp at hlen
    | cons y v =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [Ideal.ofList_cons, sup_le_iff, Ideal.span_singleton_le_iff_mem] at hu hj
      rw [Ideal.ofList_cons, Ideal.ofList_cons, sup_assoc, sup_le_iff,
        Ideal.span_singleton_le_iff_mem] at hle
      have hux : ∀ a ∈ u, a ∈ (⊥ : Ideal R).jacobson := fun _ h => hu.2 (Ideal.subset_span h)
      have hvy : ∀ a ∈ v, a ∈ (⊥ : Ideal R).jacobson := fun _ h => hj.2 (Ideal.subset_span h)
      obtain ⟨hv', hy⟩ := (first_last hj.1 hvy).mp hv
      obtain ⟨z, hz, hr, t, ht, he⟩ := adjust _ hu.1 hj.1 hle.1 hy
      have hh := (isWeaklyRegular_cons_iff M z v).mp ((first_last hz hvy).mpr ⟨hv', hr⟩)
      let I := Ideal.ofList u ⊔ Module.annihilator R (QuotSMulTop z M)
      have hI : Ideal.ofList u ⊔ Module.annihilator R M ≤ I :=
        sup_le_sup_left (LinearMap.annihilator_le_of_surjective _
          (Submodule.mkQ_surjective _)) _
      have hx : x ∈ I := by
        have h₁ : z ∈ I := (show Module.annihilator R (QuotSMulTop z M) ≤ I from le_sup_right) (QuotSMulTop.mem_annihilator M z)
        apply (I.unit_mul_mem_iff_mem ht).mp
        simpa using I.sub_mem h₁ (hI he)
      have hquot := ih hh.2 hu.2 hj.2 hlen (hle.2.trans
        (sup_le (I.span_singleton_le_iff_mem.mpr hx) hI))
      have hreg := (isWeaklyRegular_cons_iff M z u).mpr ⟨hh.1, hquot⟩
      obtain ⟨hu', hz'⟩ := (first_last hz hux).mp hreg
      exact (first_last hu.1 hux).mpr
        ⟨hu', regular_congr (kills_quotient _ M he) hz'⟩

end
end ConjectureE.GeometricCohomology.Parameters
