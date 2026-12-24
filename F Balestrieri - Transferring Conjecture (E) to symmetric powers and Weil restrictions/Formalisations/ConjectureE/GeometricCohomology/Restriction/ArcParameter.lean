import ConjectureE.GeometricCohomology.Restriction.AnalyticArcs
import Mathlib.Analysis.Complex.HasPrimitives

/-! # Parameter integrals preserve arc holomorphy -/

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

variable {A : Arcs M} [CompactSpace N]

theorem horizontal_mem {a b : ℂ} {t : ℝ} (ht : t ∈ Set.uIcc a.re b.re) :
    t + a.im * I ∈ Rectangle a b := by
  simp only [Rectangle,mem_reProdIm,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,
    add_im,mul_I_im,zero_add]
  exact ⟨ht,Set.left_mem_uIcc⟩

theorem vertical_mem {a b : ℂ} {t : ℝ} (ht : t ∈ Set.uIcc a.im b.im) :
    b.re + t * I ∈ Rectangle a b := by
  simp only [Rectangle,mem_reProdIm,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,
    add_im,mul_I_im,zero_add]
  exact ⟨Set.right_mem_uIcc,ht⟩

theorem eval_wedge {a b : ℂ} (f : ℂ → C(N,ℂ)) (h : ContinuousOn f (Rectangle a b)) (v : N) :
    (wedgeIntegral a b f) v = wedgeIntegral a b (fun z => f z v) := by
  let L : C(N,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ v
  have hh : ContinuousOn (fun t : ℝ => f (t + a.im * I)) (Set.uIcc a.re b.re) :=
    h.comp (by fun_prop) (fun _ ht => horizontal_mem ht)
  have hv : ContinuousOn (fun t : ℝ => f (b.re + t * I)) (Set.uIcc a.im b.im) :=
    h.comp (by fun_prop) (fun _ ht => vertical_mem ht)
  change L (wedgeIntegral a b f) = _
  rw [wedgeIntegral,map_add,map_smul,← L.intervalIntegral_comp_comm hh.intervalIntegrable,
    ← L.intervalIntegral_comp_comm hv.intervalIntegrable]
  rfl

theorem analytic_family {f : ℂ → C(N,ℂ)} {U : Set ℂ} (ho : IsOpen U) (hc : ContinuousOn f U)
    (h : ∀ t : N, DifferentiableOn ℂ (fun z => f z t) U) : DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn ho).mp ⟨?_,hc⟩
  intro a b hab
  have hba : Rectangle b a ⊆ U := by
    rwa [Rectangle,Set.uIcc_comm b.re,Set.uIcc_comm b.im]
  apply ContinuousMap.ext
  intro v
  rw [ContinuousMap.neg_apply,eval_wedge f (hc.mono hab),eval_wedge f (hc.mono hba)]
  exact (h v).isConservativeOn _ _ hab

theorem mapAt_family {f : M → C(N,ℂ)} (hs : s ∈ 𝓝 x) (hc : ContinuousOn f s)
    (h : ∀ t, Hol A (fun y => f y t) s) :
    MapAt A (eucl C(N,ℂ)) f x := by
  refine ⟨hc.continuousAt hs,?_⟩
  rintro c z h₁ rfl
  obtain ⟨U,hU,oU,iU⟩ := _root_.mem_nhds_iff.mp
    (inter_mem ((A.cont h₁).preimage_mem_nhds hs) (A.nearby h₁))
  have hd : ContinuousOn c U := fun _ hy => (A.cont (hU hy).2).continuousWithinAt
  have hf := hc.comp hd (fun _ hy => (hU hy).1)
  apply (analytic_family oU hf ?_).analyticOnNhd oU _ iU
  intro v w hw
  exact ((h v _ (hU hw).1).analytic (hU hw).2 rfl).differentiableAt.differentiableWithinAt

theorem holAt_functional (L : C(N,ℂ) →L[ℂ] ℂ) {f : M → N → ℂ} {g : M → ℂ}
    (hs : s ∈ 𝓝 x) (hc : ContinuousOn (Function.uncurry f) (s ×ˢ Set.univ))
    (h : ∀ t, Hol A (fun y => f y t) s)
    (hg : ∀ y ∈ s, ∀ u : C(N,ℂ), (∀ t, u t = f y t) → L u = g y) :
    HolAt A g x := by
  classical
  let a : C(s × N,ℂ) := ⟨fun p => f p.1 p.2,
    hc.comp_continuous (f := fun p : s × N => (p.1.val,p.2))
      (by fun_prop) (fun p => ⟨p.1.property,Set.mem_univ _⟩)⟩
  let F : M → C(N,ℂ) := Function.extend Subtype.val a.curry 0
  have he (y : s) : F y.val = a.curry y := Subtype.val_injective.extend_apply _ _ y
  have hf : ContinuousOn F s := by
    rw [continuousOn_iff_continuous_restrict,show s.restrict F = a.curry from funext he]
    exact a.curry.continuous
  have H (y) (hy : y ∈ s) (t : N) : F y t = f y t :=
    DFunLike.congr_fun (he ⟨y,hy⟩) t
  have hF : MapAt A (eucl C(N,ℂ)) F x := by
    apply mapAt_family (s := interior s) (interior_mem_nhds.mpr hs) (hf.mono interior_subset)
    intro t
    exact ((h t).mono interior_subset).congr isOpen_interior
      (fun y hy => (H y (interior_subset hy) t).symm)
  exact ((mapAt_analytic (L.analyticAt _)).comp hF).congr
    (Filter.eventually_of_mem hs fun y hy => hg y hy _ (H y hy))

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
