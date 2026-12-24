import ConjectureE.GeometricCohomology.Restriction.ComplexAxes

/-! # Splitting a holomorphic germ over a cut of a compact box -/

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

variable {K : Set (Vec n)} {a : Axis n} {c : ℝ} {D : Set (Vec n)}

def Within (g : Vec n → ℝ) (K : Set (Vec n)) (c : ℝ) : Prop :=
  ∃ x ∈ K, ∃ y ∈ K, g x ≤ c ∧ c ≤ g y

def Boxed (K : Set (Vec n)) : Prop :=
  ∀ x : Vec n, (∀ a : Axis n, Within (fun y => (a.get y).re) K (a.get x).re) → x ∈ K

theorem Within.mono {g : Vec n → ℝ} (h : Within g K c) (i : K ⊆ D) : Within g D c := by
  obtain ⟨x,hx,y,hy,h⟩ := h
  exact ⟨x,i hx,y,i hy,h⟩

theorem Boxed.le (h : Boxed K) (a : Axis n) (c : ℝ) :
    Boxed (K ∩ {x | (a.get x).re ≤ c}) := by
  intro x hx
  obtain ⟨_,_,y,hy,_,he⟩ := hx a
  exact ⟨h x (fun b => (hx b).mono Set.inter_subset_left),he.trans hy.2⟩

theorem Boxed.ge (h : Boxed K) (a : Axis n) (c : ℝ) :
    Boxed (K ∩ {x | c ≤ (a.get x).re}) := by
  intro x hx
  obtain ⟨y,hy,_,_,he,_⟩ := hx a
  exact ⟨h x (fun b => (hx b).mono Set.inter_subset_left),hy.2.trans he⟩

theorem Boxed.replace (h : Boxed K) {x : Vec n} (hx : x ∈ K) {w : ℂ}
    (hr : Within (fun y => (a.get y).re) K w.re)
    (hi : Within (fun y => (a.get y).im) K w.im) : a.put x w ∈ K := by
  apply h
  intro b
  by_cases he : b.i = a.i
  · rcases Axis.eq_or_other he with rfl | rfl
    · rwa [Axis.get_put]
    obtain ⟨y,hy,z,hz,h₁,h₂⟩ := hi
    simp only [Axis.other_eq,Axis.get_put]
    by_cases ht : a.turn = true
    · simpa only [ht,if_true] using
        (show Within (fun y => (a.get y).im) K w.im from ⟨y,hy,z,hz,h₁,h₂⟩)
    simp only [ht]
    exact ⟨z,hz,y,hy,neg_le_neg h₂,neg_le_neg h₁⟩
  rw [Axis.get_put_of_ne he]
  exact ⟨x,hx,x,hx,le_rfl,le_rfl⟩

theorem rectangle_tube (h : Boxed K) (hk : IsCompact K)
    (hc : Within (fun y => (a.get y).re) K c) (hd : IsOpen D)
    (hi : K ∩ {x | (a.get x).re = c} ⊆ D) :
    ∃ (s : Set (Vec n)) (l r : ℂ), IsOpen s ∧ K ⊆ s ∧ l.re < c ∧ c < r.re ∧
      (∀ y ∈ K, l.im < (a.get y).im ∧ (a.get y).im < r.im) ∧
      ∀ x ∈ s, ∀ w ∈ Rectangle l r, a.put x w ∈ D := by
  have hn : K.Nonempty := ⟨_,hc.choose_spec.1⟩
  let g (x) := (a.get x).im
  have hg : Continuous g := continuous_im.comp a.cont
  obtain ⟨y,hy,h₁⟩ := hk.exists_isMinOn hn hg.continuousOn
  obtain ⟨z,hz,h₂⟩ := hk.exists_isMaxOn hn hg.continuousOn
  let v (t : ℝ) : ℂ := ⟨c,t⟩
  have hv : Continuous v := by
    have e : v = fun t : ℝ => (c : ℂ) + t * I := by
      funext t
      exact Complex.ext (by simp [v]) (by simp [v])
    rw [e]
    fun_prop
  let S := v '' Set.Icc (g y) (g z)
  have hs : IsCompact S := isCompact_Icc.image hv
  have he : K ×ˢ S ⊆ (Function.uncurry a.put) ⁻¹' D := by
    rintro ⟨x,w⟩ ⟨hx,t,ht,rfl⟩
    exact hi ⟨h.replace hx hc (show Within g K t from ⟨y,hy,z,hz,ht⟩),
      show (a.get (a.put x (v t))).re = _ by rw [Axis.get_put]⟩
  obtain ⟨s,t,ho,ht,i,j,k⟩ := generalized_tube_lemma hk hs (hd.preimage a.cont_put) he
  obtain ⟨δ,hδ,H⟩ := hs.exists_cthickening_subset_open ht j
  let l : ℂ := ⟨c-δ/2,g y-δ/2⟩
  let r : ℂ := ⟨c+δ/2,g z+δ/2⟩
  refine ⟨s,l,r,ho,i,by simp [l,hδ],by simp [r,hδ],?_,?_⟩
  · intro x hx
    change g y - δ/2 < g x ∧ g x < g z + δ/2
    constructor <;> linarith [show g y ≤ g x from h₁ hx,show g x ≤ g z from h₂ hx]
  intro x hx w hw
  refine k (a := (x,w)) ⟨hx,H ?_⟩
  have hyz : g y ≤ g z := h₁ hz
  change w.re ∈ Set.uIcc (c - δ/2) (c + δ/2) ∧
    w.im ∈ Set.uIcc (g y - δ/2) (g z + δ/2) at hw
  rw [Set.uIcc_of_le (by linarith),Set.uIcc_of_le (by linarith),
    Set.mem_Icc,Set.mem_Icc] at hw
  let u := max (g y) (min (g z) w.im)
  have hu : u ∈ Set.Icc (g y) (g z) :=
    ⟨le_max_left ..,max_le hyz (min_le_left ..)⟩
  refine Metric.mem_cthickening_of_dist_le w (v u) δ S ⟨u,hu,rfl⟩ ?_
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |w.re-c| + |w.im-u| ≤ δ
  have e₁ : |w.re-c| ≤ δ/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have e₂ : |w.im-u| ≤ δ/2 := by
    unfold u
    rw [abs_le]
    constructor <;> cases le_total (g z) w.im with
    | inl h => rw [min_eq_left h,max_eq_right hyz]; linarith
    | inr h =>
      rw [min_eq_right h]
      cases le_total (g y) w.im with
      | inl h => rw [max_eq_right h]; linarith
      | inr h => rw [max_eq_left h]; linarith
  linarith

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
