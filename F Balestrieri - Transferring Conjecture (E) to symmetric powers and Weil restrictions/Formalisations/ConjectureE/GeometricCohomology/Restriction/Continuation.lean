import ConjectureE.GeometricCohomology.Restriction.FiniteSections

/-! # Unique continuation for line bundle sections and local roots of unity -/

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

variable {A : Arcs M} {ι : Type} {f g : M → ℂ}

theorem unique_ball {x : Vec n} {r : ℝ} {f g : Vec n → ℂ}
    (hf : Hol (eucl (Vec n)) f (ball x r)) (hg : Hol (eucl (Vec n)) g (ball x r))
    {u : Vec n} (hu : u ∈ ball x r) (he : f =ᶠ[𝓝 u] g) : Set.EqOn f g (ball x r) := by
  intro v hv
  let c (z : ℂ) := z • (v - u) + u
  have hc z : AnalyticAt ℂ c z := (analyticAt_id.smul analyticAt_const).add analyticAt_const
  have e₀ : c 0 = u := by simp [c]
  have e₁ : c 1 = v := by simp [c]
  let U := c ⁻¹' ball x r
  have hU : Convex ℝ U := by
    intro w hw z hz a b ha hb h
    have e : c (a • w + b • z) = a • c w + b • c z := by
      unfold c
      rw [add_smul,smul_assoc,smul_assoc,smul_add,smul_add,add_add_add_comm,
        ← add_smul,h,one_smul]
    change c _ ∈ ball x r
    exact e.symm ▸ (convex_ball x r) hw hz ha hb h
  have ha (f : Vec n → ℂ) (h : Hol (eucl (Vec n)) f (ball x r)) : AnalyticOnNhd ℂ (f ∘ c) U :=
    fun z hz => (h _ hz).analytic (hc z) rfl
  have h₀ : (0 : ℂ) ∈ U := show c 0 ∈ ball x r by rwa [e₀]
  have h₁ : (1 : ℂ) ∈ U := show c 1 ∈ ball x r by rwa [e₁]
  have h := (ha f hf).eqOn_of_preconnected_of_eventuallyEq (ha g hg)
    hU.isPreconnected h₀ (he.comp_tendsto (show Tendsto c (𝓝 0) (𝓝 u) by
      rw [← e₀]; exact (hc 0).continuousAt))
  simpa only [Function.comp_apply,e₁] using h h₁

theorem Modelled.continuation (a : Modelled A n) (hs : s ∈ 𝓝 x) :
    ∃ t ∈ 𝓝 x, t ⊆ s ∧ ∀ f g : M → ℂ, Hol A f s → Hol A g s →
      ∀ y ∈ t, f =ᶠ[𝓝 y] g → Set.EqOn f g t := by
  obtain ⟨e,he,hx⟩ := a x
  have hu := e.map_target hx
  have hp := (he.forward _ hu).cont.preimage_mem_nhds (show s ∈ 𝓝 (e (e.symm x)) by
    rwa [e.right_inv hx])
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds hu) hp)
  let B := ball (e.symm x) r
  refine ⟨e '' B,?_,Set.image_subset_iff.mpr fun _ hy => (h hy).2,?_⟩
  · simpa only [e.right_inv hx] using e.image_mem_nhds hu (ball_mem_nhds _ hr)
  rintro f g hf hg _ ⟨u,hu,rfl⟩ hfg _ ⟨v,hv,rfl⟩
  have H (f : M → ℂ) (hf : Hol A f s) : Hol (eucl (Vec n)) (f ∘ e) B :=
    hf.comp (fun _ hz => he.forward _ (h hz).1) (fun _ hz => (h hz).2)
  exact unique_ball (H f hf) (H g hg) hu
    (hfg.comp_tendsto (he.forward _ (h hu).1).cont) hv

theorem Line.fresh [PreconnectedSpace M] (a : Modelled A n) {L : Line A ι}
    {s : L.sections} (hs : s ≠ 0) {i : ι} (hx : x ∈ L.U i) :
    ∃ᶠ y in 𝓝 x, s.val i y ≠ 0 := by
  let Z := {x : M | ∃ i, x ∈ L.U i ∧ ∀ᶠ y in 𝓝 x, s.val i y = 0}
  have hz (x : M) (h : x ∈ Z) (j : ι) (hj : x ∈ L.U j) :
      ∀ᶠ y in 𝓝 x, s.val j y = 0 := by
    obtain ⟨i,hi,he⟩ := h
    filter_upwards [he,(L.opened _).mem_nhds hi,(L.opened _).mem_nhds hj] with y he hi hj
    rw [s.2.2.2 j i y hj hi,he,mul_zero]
  have ho : IsOpen Z := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨i,hi,he⟩
    filter_upwards [(L.opened _).mem_nhds hi,eventually_eventually_nhds.mpr he] with y hy he
    exact ⟨i,hy,he⟩
  have hc : IsClosed Z := by
    refine isClosed_iff_frequently.mpr fun x h => ?_
    obtain ⟨j,hj⟩ := L.covered x
    obtain ⟨t,ht,htj,hc⟩ := a.continuation ((L.opened _).mem_nhds hj)
    obtain ⟨y,hy,hy'⟩ := (h.and_eventually (eventually_mem_set.mpr ht)).exists
    have e := hc _ _ (s.2.1 j) (hol_const 0) y hy' (hz _ hy j (htj hy'))
    exact ⟨j,hj,Filter.mem_of_superset ht fun _ h => e h⟩
  by_contra! h
  have he : Z = Set.univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨x,i,hx,h⟩
  exact hs (Line.section_ext fun j y hy => (hz y (by rw [he]; trivial) j hy).self_of_nhds)

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
