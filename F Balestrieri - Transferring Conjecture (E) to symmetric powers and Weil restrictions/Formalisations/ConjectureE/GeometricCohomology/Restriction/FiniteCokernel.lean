import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A finite-cokernel lemma for compact perturbations -/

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

open Function
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [CompleteSpace D] [CompleteSpace E] [CompleteSpace F]

omit [CompleteSpace F] in
theorem onto_of_approx (f : E →L[ℂ] F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ y, ‖y‖ = 1 → ∃ x, ‖x‖ ≤ b ∧ ‖y - f x‖ ≤ 1 / 2) : Surjective f := by
  have ht (y) : ∃ x, ‖x‖ ≤ b * ‖y‖ ∧ ‖y - f x‖ ≤ 1 / 2 * ‖y‖ := by
    by_cases h0 : y = 0
    · exact ⟨0,by simp [h0],by simp [h0]⟩
    let c : ℂ := ‖y‖
    have hc : ‖c‖ = ‖y‖ := by simp [c]
    have hn : c ≠ 0 := by simp [c,h0]
    obtain ⟨x,hx,he⟩ := h (c⁻¹ • y) (by rw [norm_smul,norm_inv,hc,inv_mul_cancel₀
      (norm_ne_zero_iff.mpr h0)])
    refine ⟨c • x,by rw [norm_smul,hc,mul_comm]; gcongr,?_⟩
    calc
      _ = ‖c • (c⁻¹ • y - f x)‖ := by rw [smul_sub,smul_inv_smul₀ hn,map_smul]
      _ ≤ _ := by rw [norm_smul,hc,mul_comm]; gcongr
  choose g h₁ h₂ using ht
  let d z := z - f (g z)
  intro y
  let r (n : ℕ) := d^[n] y
  have dr (n) : r (n+1) = d (r n) := iterate_succ_apply' _ _ _
  have hr (n) : ‖r n‖ ≤ (1/2)^n * ‖y‖ := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [dr]
      apply (h₂ _).trans
      rw [pow_succ',mul_assoc]
      gcongr
  have hs : Summable (fun n => g (r n)) := by
    refine Summable.of_norm_bounded ((summable_geometric_two.mul_right ‖y‖).mul_left b)
      (fun n => (h₁ _).trans (mul_le_mul_of_nonneg_left (hr _) hb))
  refine ⟨∑' n, g (r n),?_⟩
  have hlim := (f.hasSum hs.hasSum).tendsto_sum_nat
  have hf (n) : f (g (r n)) = r n - r (n+1) := by
    rw [dr]
    change _ = _ - (r n - f (g (r n)))
    rw [sub_sub_cancel]
  simp only [hf,Finset.sum_range_sub'] at hlim
  have h0 := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun n => norm_nonneg _) hr ((summable_geometric_two.mul_right ‖y‖).tendsto_atTop_zero))
  have hlim' := (show Tendsto (fun _ : ℕ => r 0) atTop (𝓝 y) from tendsto_const_nhds).sub h0
  rw [sub_zero] at hlim'
  exact tendsto_nhds_unique hlim hlim'

theorem finite_cokernel (f : E →L[ℂ] F) (g : D →L[ℂ] F)
    (hg : ∀ r > 0, IsCompact (closure (g '' closedBall 0 r)))
    (hs : ∀ y, ∃ x d, f x + g d = y) :
    Module.Finite ℂ (F ⧸ LinearMap.range f.toLinearMap) := by
  obtain ⟨c,hc,h⟩ := (f.coprod g).exists_preimage_norm_le (fun y => by
    obtain ⟨x,d,he⟩ := hs y
    exact ⟨(x,d),he⟩)
  obtain ⟨s,_,hf,hi⟩ := (hg c hc).finite_cover_balls (show (0:ℝ) < 1 / 2 by norm_num)
  let V := Submodule.span ℂ s
  haveI : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ hf
  haveI := FiniteDimensional.complete ℂ V
  have sur : Surjective (f.coprod V.subtypeL) := by
    refine onto_of_approx _ (b := max c (‖g‖ * c + 1)) (hc.le.trans (le_max_left ..)) ?_
    intro y hy
    obtain ⟨⟨x,d⟩,he,hb⟩ := h y
    rw [Prod.norm_def,hy,mul_one,max_le_iff] at hb
    obtain ⟨v,hv,hd⟩ := Set.mem_iUnion₂.mp (hi (subset_closure
      (show g d ∈ g '' closedBall 0 c from ⟨d,by simpa using hb.2,rfl⟩)))
    rw [mem_ball,dist_eq_norm] at hd
    refine ⟨(x,⟨v,Submodule.subset_span hv⟩),?_,?_⟩
    · rw [Prod.norm_def]
      apply max_le_max hb.1
      change ‖v‖ ≤ _
      have hgd := (g.le_opNorm d).trans (mul_le_mul_of_nonneg_left
        (show ‖d‖ ≤ c from hb.2) (norm_nonneg _))
      have ht := norm_sub_le (g d) (g d - v)
      rw [sub_sub_cancel] at ht
      linarith
    · change ‖y - (f x + v)‖ ≤ _
      change f x + g d = y at he
      rw [← he,add_sub_add_left_eq_sub]
      exact hd.le
  let W := LinearMap.range f.toLinearMap
  apply Module.Finite.of_surjective (W.mkQ.comp V.subtype)
  intro z
  obtain ⟨y,rfl⟩ := W.mkQ_surjective z
  obtain ⟨⟨x,v⟩,rfl⟩ := sur y
  refine ⟨v,?_⟩
  change W.mkQ v = W.mkQ (f x + v)
  have he : W.mkQ (f x) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr ⟨x,rfl⟩
  rw [map_add,he,zero_add]

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
