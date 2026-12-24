import Mathlib.Analysis.Normed.Group.Uniform

/-! # Uniform denominators and limits of rational sequences -/

open Filter Topology
namespace ConjectureE.Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {α : Type} {l : Filter α} {x y : α → ℝ} {a : ℝ}

/-- Multiplication by one nonzero integer clears the denominators at
all sufficiently late terms of the sequence. -/
def CommonDenominator (l : Filter α) (x : α → ℝ) : Prop :=
  ∃ D : ℤ, D ≠ 0 ∧ ∀ᶠ i in l, (D : ℝ) * x i ∈ Set.range ((↑) : ℤ → ℝ)

namespace CommonDenominator

theorem integer (h : ∀ᶠ i in l, x i ∈ Set.range ((↑) : ℤ → ℝ)) :
    CommonDenominator l x :=
  ⟨1,one_ne_zero,by simpa using h⟩

theorem rational (r : ℚ) : CommonDenominator l (fun _ => (r : ℝ)) := by
  refine ⟨r.den,by exact_mod_cast r.den_ne_zero,Eventually.of_forall fun _ => ⟨r.num,?_⟩⟩
  rw [Int.cast_natCast,Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast r.den_ne_zero : (r.den : ℝ) ≠ 0)]

theorem congr (h : CommonDenominator l x) (e : x =ᶠ[l] y) : CommonDenominator l y := by
  obtain ⟨D,n,H⟩ := h
  refine ⟨D,n,?_⟩
  filter_upwards [e,H] with i he hi
  rwa [← he]

theorem sub (h : CommonDenominator l x) (k : CommonDenominator l y) :
    CommonDenominator l (fun i => x i - y i) := by
  obtain ⟨D,n,H⟩ := h
  obtain ⟨E,m,K⟩ := k
  refine ⟨D*E,mul_ne_zero n m,?_⟩
  filter_upwards [H,K] with i hi ki
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := ki
  refine ⟨E*a-D*b,?_⟩
  simp only [Int.cast_mul,Int.cast_sub,ha,hb]
  ring

theorem mul (h : CommonDenominator l x) (k : CommonDenominator l y) :
    CommonDenominator l (fun i => x i * y i) := by
  obtain ⟨D,n,H⟩ := h
  obtain ⟨E,m,K⟩ := k
  refine ⟨D*E,mul_ne_zero n m,?_⟩
  filter_upwards [H,K] with i hi ki
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := ki
  refine ⟨a*b,?_⟩
  simp only [Int.cast_mul,ha,hb]
  ring

theorem add (h : CommonDenominator l x) (k : CommonDenominator l y) :
    CommonDenominator l (fun i => x i + y i) := by
  simpa only [Rat.cast_zero,zero_sub,sub_neg_eq_add] using h.sub ((rational 0).sub k)

theorem div_int (h : CommonDenominator l x) (z : ℤ) :
    CommonDenominator l (fun i => x i / (z : ℝ)) := by
  simpa only [Rat.cast_inv,Rat.cast_intCast,div_eq_mul_inv] using h.mul (rational (z : ℚ)⁻¹)

theorem sum {J : Type} (S : Finset J) (f : J → α → ℝ)
    (h : ∀ j ∈ S, CommonDenominator l (f j)) :
    CommonDenominator l fun i => ∑ j ∈ S, f j i := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (rational (l := l) 0)
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem rational_limit [l.NeBot] (h : CommonDenominator l x) (t : Tendsto x l (𝓝 a)) :
    ∃ r : ℚ, (r : ℝ) = a := by
  obtain ⟨D,n,H⟩ := h
  obtain ⟨z,hz⟩ := Real.isClosed_range_intCast.mem_of_tendsto (t.const_mul (D : ℝ)) H
  refine ⟨(z : ℚ) / D,?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,hz,mul_div_cancel_left₀ _
    (by exact_mod_cast n : (D : ℝ) ≠ 0)]

theorem zero_limit (h : CommonDenominator l x) (t : Tendsto x l (𝓝 0)) :
    ∀ᶠ i in l, x i = 0 := by
  obtain ⟨D,n,H⟩ := h
  have h' := (t.const_mul (D : ℝ)).abs
  rw [mul_zero,abs_zero] at h'
  filter_upwards [H,h'.eventually (gt_mem_nhds zero_lt_one)] with i hi hm
  obtain ⟨z,hz⟩ := hi
  change |(D : ℝ) * x i| < 1 at hm
  rw [← hz,← Int.cast_abs] at hm
  have e : z = 0 := by
    have H : |z| < 1 := by exact_mod_cast hm
    rw [abs_lt] at H
    omega
  rw [e,Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (by exact_mod_cast n)

end CommonDenominator

end
end ConjectureE.Hilbert
