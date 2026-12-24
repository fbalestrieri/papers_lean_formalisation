import ConjectureE.GeometricCohomology.Restriction.EulerEstimate

/-! # Division by a coordinate using the Cauchy formula -/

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
variable {a b : ℂ} {A : Arcs M} {f g : M → ℂ} {P : M → ℂ → M}

def slopeBranch (a b : ℂ) (P : M → ℂ → M) (g f : M → ℂ) (x : M) :=
  wedgeIntegral a b (cauchy (dslope (f ∘ P x) 0) (g x))

theorem slope_piece (ho : IsOpen s) (hg : Hol A g s) (hf : Hol A f u)
    (hc : Continuous (Function.uncurry P)) (hm : ∀ x w, MapAt A A (fun y => P y w) x)
    (h : ∀ x ∈ s, ∀ w ∈ Rectangle a b, P x w ∈ u) (h₀ : 0 ∈ Rectangle a b)
    (ha : 0 ∈ avoids a b)
    (p : ℝ → ℂ) (hp : Continuous p) {c d : ℝ} (hi : Set.MapsTo p (Set.uIcc c d) (Rectangle a b))
    (hn : ∀ z ∈ avoids a b, ∀ t, p t ≠ z) :
    Hol A (fun x => ∫ t : ℝ in c..d, cauchy (dslope (f ∘ P x) 0) (g x) (p t))
      (s ∩ g ⁻¹' avoids a b) := by
  let V := s ∩ g ⁻¹' avoids a b
  have hv : IsOpen V := hg.continuousOn.isOpen_inter_preimage ho (avoids_open _ _)
  have he (x t) : dslope (f ∘ P x) 0 (p t) = (f (P x (p t)) - f (P x 0)) / p t := by
    rw [eq_div_iff (hn 0 ha t),mul_comm]
    simpa only [smul_eq_mul,sub_zero] using sub_smul_dslope (f ∘ P x) 0 (p t)
  intro x hx
  refine holAt_integral (hv.mem_nhds hx) ?_ ?_
  · simp only [cauchy,he]
    have H (q : ℝ → ℂ) (hq : Continuous q) (hq' : Set.MapsTo q (Set.uIcc c d) (Rectangle a b)) :
        ContinuousOn (fun y : M × ℝ => f (P y.1 (q y.2))) (V ×ˢ Set.uIcc c d) :=
      hf.continuousOn.comp (hc.comp (continuous_fst.prodMk (hq.comp continuous_snd))).continuousOn
        (fun y hy => h y.1 hy.1.1 _ (hq' hy.2))
    exact (((H p hp hi).sub (H _ continuous_const (fun _ _ => h₀))).div
      (hp.comp continuous_snd).continuousOn (fun y _ => hn _ ha y.2)).div
        ((hp.comp continuous_snd).continuousOn.sub
          (hg.continuousOn.comp continuous_fst.continuousOn (fun _ hy => hy.1.1)))
        (fun y hy => sub_ne_zero.mpr (hn _ hy.1.2 y.2))
  intro t ht y hy
  simp only [cauchy,he]
  have H (w) (hw : w ∈ Rectangle a b) : HolAt A (fun z => f (P z w)) y :=
    MapAt.comp (f := fun z => P z w) (hf _ (h y hy.1 _ hw)) (hm y w)
  exact (((H _ (hi ht)).sub (H _ h₀)).div (holAt_const (p t)) (hn _ ha t)).div
    ((holAt_const (p t)).sub (hg _ hy.1)) (sub_ne_zero.mpr (hn _ hy.2 t))

theorem hol_slope_branch (ho : IsOpen s) (hg : Hol A g s) (hf : Hol A f u)
    (hc : Continuous (Function.uncurry P)) (hm : ∀ x w, MapAt A A (fun y => P y w) x)
    (h : ∀ x ∈ s, ∀ w ∈ Rectangle a b, P x w ∈ u)
    (h₀ : 0 ∈ Rectangle a b) (ha : 0 ∈ avoids a b) :
    Hol A (slopeBranch a b P g f) (s ∩ g ⁻¹' avoids a b) := by
  have hh := slope_piece ho hg hf hc hm h h₀ ha (fun t => t + a.im * I) (by fun_prop)
    (c := a.re) (d := b.re) (fun _ ht => horizontal_mem ht) (fun _ h => horizontal_ne h)
  have hv := slope_piece ho hg hf hc hm h h₀ ha (fun t => b.re + t * I) (by fun_prop)
    (c := a.im) (d := b.im) (fun _ ht => vertical_mem ht) (fun _ h => vertical_ne h)
  exact hh.add (hv.smul I)

theorem hol_slope (ho : IsOpen s) (hg : Hol A g s) (hf : Hol A f u)
    (hc : Continuous (Function.uncurry P)) (hm : ∀ x w, MapAt A A (fun y => P y w) x)
    (ha : ∀ x w, MapAt (eucl ℂ) A (P x) w)
    (h : ∀ x ∈ s, ∀ w ∈ Rectangle a b, P x w ∈ u) (h₀ : 0 ∈ inside a b) :
    Hol A (fun x => dslope (f ∘ P x) 0 (g x)) (s ∩ g ⁻¹' inside a b) := by
  have H := hol_slope_branch ho hg hf hc hm h (inside_rect h₀) (avoids_both h₀).1
  have G := hol_slope_branch ho hg hf hc hm (a := b) (b := a)
    (fun x hx d hd => h x hx d (by rwa [flip])) (by rw [flip]; exact inside_rect h₀)
      (avoids_both h₀).2
  have hh : Hol A (fun x => (slopeBranch a b P g f x + slopeBranch b a P g f x) /
      weight a b 0) (s ∩ g ⁻¹' inside a b) :=
    fun x hx => ((H x ⟨hx.1,(avoids_both hx.2).1⟩).add
      (G x ⟨hx.1,(avoids_both hx.2).2⟩)).div (holAt_const _) (weight_ne h₀)
  refine hh.congr (hg.continuousOn.isOpen_inter_preimage ho (inside_open _ _)) ?_
  intro x hx
  have hd : DifferentiableOn ℂ (f ∘ P x) (Rectangle a b) := by
    intro w hw
    have H := (hf _ (h x hx.1 w hw)).analytic (ha x w |>.arc
      (c := id) (z := w) (show AnalyticAt ℂ id w from analyticAt_id) rfl) rfl
    exact H.differentiableAt.differentiableWithinAt
  have hds := (differentiableOn_dslope
    (mem_of_superset ((inside_open _ _).mem_nhds h₀) inside_rect)).mpr hd
  rw [div_eq_iff (weight_ne h₀)]
  exact (formula hx.2 hds).trans (by rw [weight_constant hx.2 h₀])
end Rect

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
