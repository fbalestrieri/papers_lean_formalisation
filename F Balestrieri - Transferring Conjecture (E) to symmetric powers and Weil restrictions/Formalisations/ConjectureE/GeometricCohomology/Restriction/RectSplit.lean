import ConjectureE.GeometricCohomology.Restriction.RectScalar

/-! # A holomorphic splitting across a coordinate cut -/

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

def branch (a b : ℂ) (P : M → ℂ → M) (g f : M → ℂ) (x : M) :=
  wedgeIntegral a b (cauchy (f ∘ P x) (g x))

theorem branch_piece (ho : IsOpen s) (hg : Hol A g s) (hf : Hol A f u)
    (hc : Continuous (Function.uncurry P)) (hm : ∀ x w, MapAt A A (fun y => P y w) x)
    (h : ∀ x ∈ s, ∀ w ∈ Rectangle a b, P x w ∈ u)
    (p : ℝ → ℂ) (hp : Continuous p) {c d : ℝ} (hi : Set.MapsTo p (Set.uIcc c d) (Rectangle a b))
    (hn : ∀ z ∈ avoids a b, ∀ t, p t ≠ z) :
    Hol A (fun x => ∫ t : ℝ in c..d, cauchy (f ∘ P x) (g x) (p t)) (s ∩ g ⁻¹' avoids a b) := by
  let V := s ∩ g ⁻¹' avoids a b
  have hv : IsOpen V := hg.continuousOn.isOpen_inter_preimage ho (avoids_open _ _)
  intro x hx
  refine holAt_integral (hv.mem_nhds hx) ?_ ?_
  · have H : ContinuousOn (fun y : M × ℝ => f (P y.1 (p y.2))) (V ×ˢ Set.uIcc c d) :=
      hf.continuousOn.comp (hc.comp (continuous_fst.prodMk (hp.comp continuous_snd))).continuousOn
        (fun y hy => h y.1 hy.1.1 _ (hi hy.2))
    exact H.div ((hp.comp continuous_snd).continuousOn.sub
      (hg.continuousOn.comp continuous_fst.continuousOn (fun _ hy => hy.1.1)))
      (fun y hy => sub_ne_zero.mpr (hn _ hy.1.2 y.2))
  intro t ht y hy
  have H : HolAt A (fun z => f (P z (p t))) y := MapAt.comp
    (f := fun z => P z (p t)) (hf _ (h y hy.1 _ (hi ht))) (hm y (p t))
  exact H.div
    ((holAt_const (p t)).sub (hg _ hy.1)) (sub_ne_zero.mpr (hn _ hy.2 t))

theorem hol_branch (ho : IsOpen s) (hg : Hol A g s) (hf : Hol A f u)
    (hc : Continuous (Function.uncurry P)) (hm : ∀ x w, MapAt A A (fun y => P y w) x)
    (h : ∀ x ∈ s, ∀ w ∈ Rectangle a b, P x w ∈ u) :
    Hol A (branch a b P g f) (s ∩ g ⁻¹' avoids a b) := by
  have hh := branch_piece ho hg hf hc hm h (fun t => t + a.im * I) (by fun_prop)
    (c := a.re) (d := b.re) (fun _ ht => horizontal_mem ht) (fun _ h => horizontal_ne h)
  have hv := branch_piece ho hg hf hc hm h (fun t => b.re + t * I) (by fun_prop)
    (c := a.im) (d := b.im) (fun _ ht => vertical_mem ht) (fun _ h => vertical_ne h)
  exact hh.add (hv.smul I)

theorem split (ho : IsOpen s) (hg : Hol A g s) (hf : Hol A f u)
    (hc : Continuous (Function.uncurry P)) (hm : ∀ x w, MapAt A A (fun y => P y w) x)
    (ha : ∀ x w, MapAt (eucl ℂ) A (P x) w) (he : ∀ x, P x (g x) = x)
    (h : ∀ x ∈ s, ∀ w ∈ Rectangle a b, P x w ∈ u) {c : ℝ} (hl : a.re < c) (hr : c < b.re)
    (hs : t ⊆ s) (hi : ∀ x ∈ t, a.im < (g x).im ∧ (g x).im < b.im) (ht : t.Nonempty) :
    ∃ (U V : Set M) (l r : M → ℂ), IsOpen U ∧ IsOpen V ∧
      t ∩ {x | (g x).re ≤ c} ⊆ U ∧ t ∩ {x | c ≤ (g x).re} ⊆ V ∧
      U ∩ V ⊆ u ∧ Hol A l U ∧ Hol A r V ∧ ∀ x ∈ U ∩ V, l x - r x = f x := by
  let L : Set ℂ := {z | z.re < b.re ∧ a.im < z.im ∧ z.im < b.im}
  let R : Set ℂ := {z | a.re < z.re ∧ a.im < z.im ∧ z.im < b.im}
  have oL : IsOpen L := (isOpen_lt continuous_re continuous_const).inter <|
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have oR : IsOpen R := (isOpen_lt continuous_const continuous_re).inter <|
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  obtain ⟨y,hy⟩ := ht
  let z : ℂ := ⟨c,(g y).im⟩
  have hz : z ∈ inside a b := ⟨hl,hr,hi y hy⟩
  let w := weight a b z
  have h₁ := hol_branch ho hg hf hc hm h
  have h₂ := hol_branch ho hg hf hc hm (a := b) (b := a)
    (fun x hx d hd => h x hx d (by rwa [flip]))
  let U := s ∩ g ⁻¹' L
  let V := s ∩ g ⁻¹' R
  have hin (x : M) (hx : x ∈ U ∩ V) : g x ∈ inside a b :=
    ⟨hx.2.2.1,hx.1.2.1,hx.1.2.2⟩
  refine ⟨U,V,fun x => branch a b P g f x / w,fun x => -(branch b a P g f x / w),
    hg.continuousOn.isOpen_inter_preimage ho oL,hg.continuousOn.isOpen_inter_preimage ho oR,
    fun x hx => ⟨hs hx.1,hx.2.trans_lt hr,hi x hx.1⟩,
    fun x hx => ⟨hs hx.1,hl.trans_le hx.2,hi x hx.1⟩,?_,?_,?_,?_⟩
  · intro x hx
    simpa only [he] using h x hx.1.1 _ (inside_rect (hin x hx))
  · intro x hx
    exact (h₁ x ⟨hx.1,hx.2.1.ne,hx.2.2.1.ne'⟩).div (holAt_const w) (weight_ne hz)
  · intro x hx
    exact ((h₂ x ⟨hx.1,hx.2.1.ne',hx.2.2.2.ne⟩).div (holAt_const w) (weight_ne hz)).neg
  intro x hx
  have hd : DifferentiableOn ℂ (f ∘ P x) (Rectangle a b) := by
    intro v hv
    have H := (hf _ (h x hx.1.1 v hv)).analytic (ha x v |>.arc
      (c := id) (z := v) (show AnalyticAt ℂ id v from analyticAt_id) rfl) rfl
    exact H.differentiableAt.differentiableWithinAt
  rw [sub_neg_eq_add,← add_div,div_eq_iff (weight_ne hz)]
  exact (formula (hin x hx) hd).trans (by rw [Function.comp_apply,he,weight_constant (hin x hx) hz])

end Rect

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
