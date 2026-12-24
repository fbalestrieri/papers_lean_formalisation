import Transfer.Primary
import Mathlib.Algebra.Module.Torsion.Basic

/-! # The finite direct sum of primary components in §1.2 -/

namespace ConjectureE.Transfer.Primary
open scoped DirectSum Function
open Submodule
noncomputable section

variable {A : Type*} [AddCommGroup A] {P : Finset ℕ}

/-- The union of the subgroups killed by powers of d, interpreted as
a submodule over ℤ. For prime d this is the individual primary part. -/
def part (A : Type*) [AddCommGroup A] (d : ℕ) : Submodule ℤ A :=
  ⨆ r : ℕ, torsionBy ℤ A ((d : ℤ)^r)

theorem mem_part {d : ℕ} {x : A} : x ∈ part A d ↔ ∃ r : ℕ, d^r • x = 0 := by
  have hm : Monotone fun r : ℕ => torsionBy ℤ A ((d : ℤ)^r) :=
    fun _ _ h => torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow _ h)
  rw [part,mem_iSup_of_directed _ hm.directed_le]
  simp only [mem_torsionBy_iff,← Nat.cast_pow,Nat.cast_smul_eq_nsmul]

theorem part_mono {a b : ℕ} (h : a ∣ b) : part A a ≤ part A b := by
  apply iSup_mono
  intro r
  exact torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow_of_dvd (by exact_mod_cast h) r)

theorem disjoint_parts {a b : ℕ} (h : a.Coprime b) : Disjoint (part A a) (part A b) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  obtain ⟨i,hi⟩ := mem_part.mp hx
  obtain ⟨j,hj⟩ := mem_part.mp hy
  obtain ⟨u,v,e⟩ := (h.pow i j).isCoprime
  simpa only [add_smul,mul_smul,Nat.cast_smul_eq_nsmul,hi,hj,smul_zero,zero_add,one_smul]
    using (congrArg (· • x) e).symm

variable (hP : ∀ p ∈ P, Nat.Prime p)
include hP

theorem independent : iSupIndep (fun p : P => part A p.val) := by
  intro p
  have hp := hP p p.property
  have hc : p.val.Coprime ((P.erase p.val).prod id) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hq
    exact (Nat.coprime_primes hp (hP q hq')).mpr (Ne.symm hne)
  refine (disjoint_parts hc).mono_right (iSup_le fun q => iSup_le fun h => ?_)
  exact part_mono (Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr
    ⟨fun e => h (Subtype.ext e),q.property⟩))

theorem span_eq : (⨆ p : P, part A p.val) = part A (P.prod id) := by
  unfold part
  rw [iSup_comm]
  apply iSup_congr
  intro r
  let f (p : ℕ) := (p : ℤ)^r
  have hc : (P : Set ℕ).Pairwise (IsCoprime on f) := by
    intro p hp q hq h
    exact ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr h).isCoprime.pow
  refine (iSup_subtype'' (P : Set ℕ) (fun p => torsionBy ℤ A (f p))).trans ?_
  refine (iSup_torsionBy_eq_torsionBy_prod hc).trans ?_
  simp only [f,Finset.prod_pow,Nat.cast_prod,id_eq]

/-- Summation identifies the direct sum of the p-primary components
with the subgroup used by the transfer arguments, including P = ∅. -/
def decomposition (A : Type*) [AddCommGroup A] :
    (⨁ p : P, part A p.val) ≃ₗ[ℤ] part A (P.prod id) :=
  (LinearEquiv.ofInjective (DirectSum.coeLinearMap (fun p : P => part A p.val))
    (independent hP).dfinsupp_lsum_injective).trans
      (LinearEquiv.ofEq _ _ (DirectSum.range_coeLinearMap.trans (span_eq hP)))

/-- The annihilation test defining `Primary` is exactly membership in
the internal direct sum from the notation of the paper. -/
theorem iff_unique_sum (x : A) :
    Primary P x ↔ ∃! z : ⨁ p : P, part A p.val,
      DirectSum.coeLinearMap (fun p : P => part A p.val) z = x := by
  have hinj : Function.Injective (DirectSum.coeLinearMap (fun p : P => part A p.val)) :=
    (independent hP).dfinsupp_lsum_injective
  change (∃ r, (P.prod id)^r • x = 0) ↔ _
  rw [← mem_part,← span_eq hP,← DirectSum.range_coeLinearMap]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,hz,fun w hw => hinj (hw.trans hz.symm)⟩
  exact fun h => h.exists

end
end ConjectureE.Transfer.Primary
