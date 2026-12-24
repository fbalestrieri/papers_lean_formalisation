import ConjectureE.PrimeDensity.PrimeMean

/-! # Linearity of the prime average and invariance under finite changes -/

open NumberField Ideal Filter Topology
namespace ConjectureE.PrimeDensity
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

namespace Mean

variable {f g : Nat.Primes → ℝ} {a b : ℝ}

theorem unique (h : Mean f a) (k : Mean f b) : a = b :=
  tendsto_nhds_unique h.limit k.limit

theorem sub (hf : Mean f a) (hg : Mean g b) : Mean (fun p => f p - g p) (a-b) := by
  constructor
  · filter_upwards [hf.summable,hg.summable] with s h k
    simp only [sub_mul]
    exact h.sub k
  apply (hf.limit.sub hg.limit).congr'
  filter_upwards [hf.summable,hg.summable] with s h k
  simp only [sub_mul,h.tsum_sub k]

theorem add (hf : Mean f a) (hg : Mean g b) : Mean (fun p => f p + g p) (a+b) := by
  constructor
  · filter_upwards [hf.summable,hg.summable] with s h k
    simp only [add_mul]
    exact h.add k
  apply (hf.limit.add hg.limit).congr'
  filter_upwards [hf.summable,hg.summable] with s h k
  simp only [add_mul,h.tsum_add k]

theorem mul (c : ℝ) (hf : Mean f a) : Mean (fun p => c * f p) (c*a) := by
  constructor
  · filter_upwards [hf.summable] with s h
    simp only [mul_assoc]
    exact h.mul_left c
  simp only [mul_assoc,tsum_mul_left]
  exact hf.limit.const_mul c

theorem finite_support (h : ∀ᶠ p in cofinite, f p = 0) : Mean f 0 := by
  classical
  have he : {p | f p ≠ 0}.Finite := h
  let S := he.toFinset
  have van (s : ℝ) (p : Nat.Primes) (hp : p ∉ S) : f p * mass s p = 0 := by
    have e : f p = 0 := of_not_not fun h => hp (he.mem_toFinset.mpr h)
    rw [e,zero_mul]
  constructor
  · exact Eventually.of_forall fun s => summable_of_ne_finset_zero (van s)
  have H := tendsto_finsetSum S (fun p _ => (mass_zero p).const_mul (f p))
  simp only [mul_zero,Finset.sum_const_zero] at H
  exact H.congr fun s => (tsum_eq_sum (van s)).symm

theorem congr (hf : Mean f a) (h : f =ᶠ[cofinite] g) : Mean g a := by
  have hd : Mean (fun p => g p - f p) 0 :=
    finite_support (h.mono fun _ he => sub_eq_zero.mpr he.symm)
  simpa only [sub_add_cancel,zero_add] using hd.add hf

theorem sum {ι : Type*} (S : Finset ι) (F : ι → Nat.Primes → ℝ) (c : ι → ℝ)
    (h : ∀ i ∈ S, Mean (F i) (c i)) :
    Mean (fun p => ∑ i ∈ S, F i p) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact finite_support (Eventually.of_forall fun _ => rfl)
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem frequent (hf : Mean f a) (ha : a ≠ 0) : ∃ᶠ p in cofinite, f p ≠ 0 := by
  intro h
  exact ha (hf.unique (finite_support (h.mono fun _ h => of_not_not h)))

end Mean

end
end ConjectureE.PrimeDensity
