import ConjectureE.GeometricCohomology.Restriction.ArcIntegral

/-! # The rectangular Cauchy formula up to a scalar -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Cartan
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter Metric Complex
variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s t u : Set M} {x : M} {n m : ℕ}

namespace Rect
variable {a b z : ℂ}

def inside (a b : ℂ) : Set ℂ :=
  {z | a.re < z.re ∧ z.re < b.re ∧ a.im < z.im ∧ z.im < b.im}

theorem inside_open (a b : ℂ) : IsOpen (inside a b) :=
  (isOpen_lt continuous_const continuous_re).inter <|
    (isOpen_lt continuous_re continuous_const).inter <|
      (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

theorem inside_rect : inside a b ⊆ Rectangle a b :=
  fun _ h => ⟨Set.Icc_subset_uIcc ⟨h.1.le,h.2.1.le⟩,
    Set.Icc_subset_uIcc ⟨h.2.2.1.le,h.2.2.2.le⟩⟩

def avoids (a b : ℂ) : Set ℂ := {z | z.re ≠ b.re ∧ z.im ≠ a.im}

theorem avoids_open (a b : ℂ) : IsOpen (avoids a b) :=
  (isOpen_ne_fun continuous_re continuous_const).inter (isOpen_ne_fun continuous_im continuous_const)

theorem avoids_both (h : z ∈ inside a b) : z ∈ avoids a b ∧ z ∈ avoids b a :=
  ⟨⟨h.2.1.ne,h.2.2.1.ne'⟩,h.1.ne',h.2.2.2.ne⟩

theorem horizontal_ne (h : z ∈ avoids a b) (t : ℝ) : t + a.im * I ≠ z :=
  fun e => h.2 (by rw [← e]; simp)

theorem vertical_ne (h : z ∈ avoids a b) (t : ℝ) : b.re + t * I ≠ z :=
  fun e => h.1 (by rw [← e]; simp)

theorem flip (a b : ℂ) : Rectangle a b = Rectangle b a := by
  rw [Rectangle,Rectangle,Set.uIcc_comm a.re,Set.uIcc_comm a.im]

def kernel (z w : ℂ) := (w - z)⁻¹

def weight (a b z : ℂ) := wedgeIntegral a b (kernel z) + wedgeIntegral b a (kernel z)

def cauchy (f : ℂ → ℂ) (z w : ℂ) := f w / (w-z)

theorem divided_path {c d : ℝ} (p : ℝ → ℂ) (hp : Continuous p)
    (hz : ∀ t, p t ≠ z) {f : ℂ → ℂ}
    (hc : ContinuousOn (fun t => f (p t)) (Set.uIcc c d)) :
    (∫ t in c..d, dslope f z (p t)) = (∫ t in c..d, cauchy f z (p t)) -
      f z * (∫ t in c..d, kernel z (p t)) := by
  have hh : Continuous (fun t => kernel z (p t)) :=
    (hp.sub continuous_const).inv₀ (fun t => sub_ne_zero.mpr (hz t))
  have hi : ContinuousOn (fun t => cauchy f z (p t)) (Set.uIcc c d) :=
    hc.div (hp.sub continuous_const).continuousOn (fun t _ => sub_ne_zero.mpr (hz t))
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi.intervalIntegrable
      ((hh.const_mul (f z)).intervalIntegrable c d)]
  exact intervalIntegral.integral_congr (fun t _ => by
    rw [dslope_of_ne _ (hz t),slope_def_field,sub_div,cauchy,kernel,div_eq_mul_inv (f z)])

theorem divided_wedge (hz : z ∈ avoids a b) {f : ℂ → ℂ}
    (hc : ContinuousOn f (Rectangle a b)) :
    wedgeIntegral a b (dslope f z) =
      wedgeIntegral a b (cauchy f z) - f z * wedgeIntegral a b (kernel z) := by
  have hh := divided_path (c := a.re) (d := b.re) _ (by fun_prop)
    (horizontal_ne hz) (f := f) (hc.comp (by fun_prop) (fun _ ht => horizontal_mem ht))
  have hv := divided_path (c := a.im) (d := b.im) _ (by fun_prop)
    (vertical_ne hz) (f := f) (hc.comp (by fun_prop) (fun _ ht => vertical_mem ht))
  unfold wedgeIntegral
  rw [hh,hv]
  simp only [smul_eq_mul]
  ring

theorem formula (hz : z ∈ inside a b) {f : ℂ → ℂ}
    (h : DifferentiableOn ℂ f (Rectangle a b)) :
    wedgeIntegral a b (cauchy f z) + wedgeIntegral b a (cauchy f z) = f z * weight a b z := by
  have H := (differentiableOn_dslope
    (mem_of_superset ((inside_open a b).mem_nhds hz) inside_rect)).mpr h
  have h' := H.isConservativeOn a b Set.Subset.rfl
  have hc' : ContinuousOn f (Rectangle b a) := (flip a b) ▸ h.continuousOn
  rw [divided_wedge (avoids_both hz).1 h.continuousOn,
    divided_wedge (avoids_both hz).2 hc'] at h'
  unfold weight
  linear_combination h'

end Rect

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
