import ConjectureE.GeometricCohomology.Jets.Friedrichs

/-! # Approximating orthogonal projection by a minimizing sequence -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

namespace Smoothing

open MeasureTheory Topology Filter Metric Set
open scoped ContDiff Convolution Topology
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem first_factor {ι κ : Type} (l : Filter ι) (m : Filter κ) :
    Tendsto Prod.fst (l.curry m) l := by
  apply tendsto_def.mpr
  intro s hs
  rw [mem_curry_iff]
  filter_upwards [hs] with i hi
  exact Eventually.of_forall fun _ => hi

theorem second_factor {ι κ : Type} (l : Filter ι) (m : Filter κ) :
    Tendsto Prod.snd (l.curry m) m := by
  apply tendsto_def.mpr
  intro s hs
  rw [mem_curry_iff]
  exact Eventually.of_forall fun _ => hs

theorem square_tendsto_zero {ι : Type} {l : Filter ι} {f : ι → ℝ}
    (h : Tendsto (fun i => (f i)^2) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have he : Tendsto (fun i => |f i|) l (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] using h.sqrt
  exact squeeze_zero_norm (fun i => le_of_eq (Real.norm_eq_abs _)) he

theorem projection_variation (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ u v, Q u v = Q v u) (x y : V) {c : ℝ} (h : ∀ t : ℝ, c ≤ Q (x+t•y) (x+t•y)) :
    (Q y x)^2 ≤ Q y y * (Q x x - c) := by
  have he := discrim_le_zero (a := Q y y) (b := 2 * Q y x) (c := Q x x - c) (by
    intro t
    have hu := h t
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hs x y] at hu
    linarith)
  unfold discrim at he
  linarith

theorem projection_midpoint (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V) {c : ℝ}
    (h : c ≤ Q ((1/2:ℝ) • (x+y)) ((1/2:ℝ) • (x+y))) :
    Q (x-y) (x-y) ≤ 2 * (Q x x - c) + 2 * (Q y y - c) := by
  simp only [map_smul,map_add,map_sub,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    smul_eq_mul] at h ⊢
  linarith

/-- Approximate minimizers in an affine space are a Cauchy sequence
and become orthogonal to its direction. No completeness of V is needed. -/
theorem projection (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ u v, Q u v = Q v u)
    (hp : ∀ u, 0 ≤ Q u u) (S : Submodule ℝ V) (x : V) :
    ∃ (u : ℕ → V) (c : ℝ), (∀ i, u i - x ∈ S) ∧ Tendsto (fun i => Q (u i) (u i)) atTop (𝓝 c) ∧
      Tendsto (fun z : ℕ × ℕ => Q (u z.1 - u z.2) (u z.1 - u z.2))
        (atTop.curry atTop) (𝓝 0) ∧
      ∀ y ∈ S, Tendsto (fun i => Q y (u i)) atTop (𝓝 0) := by
  let T : Set ℝ := {r | ∃ v, v-x ∈ S ∧ Q v v = r}
  have ht : T.Nonempty := ⟨_,x,by rw [sub_self]; exact S.zero_mem,rfl⟩
  have hb : BddBelow T := by
    refine ⟨0,?_⟩
    rintro _ ⟨v,_,rfl⟩
    exact hp v
  obtain ⟨r,_,hr,hu⟩ := exists_seq_tendsto_sInf ht hb
  choose u hS he using hu
  let c := sInf T
  have hc (v : V) (hv : v-x ∈ S) : c ≤ Q v v := csInf_le hb ⟨v,hv,rfl⟩
  have hi : Tendsto (fun i => Q (u i) (u i)) atTop (𝓝 c) := hr.congr fun i => (he i).symm
  have hj : Tendsto (fun i => Q (u i) (u i) - c) atTop (𝓝 0) := by
    simpa only [sub_self] using hi.sub_const c
  refine ⟨u,c,hS,hi,?_,?_⟩
  · have hh := ((hj.comp (first_factor atTop (atTop : Filter ℕ))).const_mul 2).add
      ((hj.comp (second_factor atTop atTop)).const_mul 2)
    rw [mul_zero,add_zero] at hh
    refine squeeze_zero (fun _ => hp _) (fun z => projection_midpoint Q _ _ (hc _ ?_)) hh
    have hu := S.smul_mem (1/2:ℝ) (S.add_mem (hS z.1) (hS z.2))
    convert hu using 1
    module
  intro y hy
  have hh := hj.const_mul (Q y y)
  rw [mul_zero] at hh
  refine square_tendsto_zero (squeeze_zero (fun _ => sq_nonneg _)
    (fun i => projection_variation Q hs _ _ (fun t => hc _ ?_)) hh)
  rw [add_sub_right_comm]
  exact S.add_mem (hS i) (S.smul_mem _ hy)

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
