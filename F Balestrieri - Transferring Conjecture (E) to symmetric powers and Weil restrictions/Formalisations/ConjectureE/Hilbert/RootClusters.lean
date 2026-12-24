import ConjectureE.Hilbert.ExactJets

/-! # Clusters of roots of monic equations and Hilbert specialization on a line -/

open Polynomial Filter Topology
namespace ConjectureE.Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {α : Type} {U : Ultrafilter α}

/-- A root cannot escape to infinity in a monic family with bounded
parameter. The reciprocal polynomial at the origin has value one. -/
theorem root_cluster {F : ℝ[X][X]} (hm : F.Monic) {x y : α → ℝ}
    (hx : Tendsto x U (𝓝 0)) (hr : ∀ᶠ i in U, eval (y i) (fibre F (x i)) = 0) :
    ∃ z, eval z (fibre F 0) = 0 ∧ Tendsto y U (𝓝 z) := by
  by_cases hb : ∃ c : ℝ, ∀ᶠ i in U, |y i| ≤ c
  · obtain ⟨c,hc⟩ := hb
    have H : (Ultrafilter.map y U : Filter ℝ) ≤ 𝓟 (Set.Icc (-c) c) := by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact hc.mono fun i hi => abs_le.mp hi
    obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds _ H
    rw [Ultrafilter.coe_map] at hz
    have hy : Tendsto y U (𝓝 z) := hz
    exact ⟨z,tendsto_nhds_unique_of_eventuallyEq (continuous_fibre F hx hy)
      tendsto_const_nhds hr,hy⟩
  have H : Tendsto (fun i => |y i|) U atTop := by
    refine tendsto_atTop.2 fun c => ?_
    have h : ∃ᶠ i in U, ¬|y i| ≤ c :=
      not_eventually.mp fun he => hb ⟨c,he⟩
    exact (Ultrafilter.frequently_iff_eventually.mp h).mono fun _ hi => le_of_not_ge hi
  have hy : Tendsto (fun i => (y i)⁻¹) U (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def,abs_inv] using tendsto_inv_atTop_zero.comp H
  have L := continuous_fibre (reflect F.natDegree F) hx hy
  have e : eval 0 (fibre (reflect F.natDegree F) 0) = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq L tendsto_const_nhds
    filter_upwards [hr,H.eventually (eventually_gt_atTop 0)] with i hi hn
    have hn' := inv_ne_zero (abs_pos.mp hn)
    rw [fibre,← reflect_map,reflection _ natDegree_map_le hn',inv_inv]
    exact mul_eq_zero_of_right _ hi
  rw [← coeff_zero_eq_eval_zero,fibre,coeff_map,coeff_reflect,revAt_le (Nat.zero_le _),
    tsub_zero,hm.coeff_natDegree,_root_.map_one] at e
  exact False.elim (one_ne_zero e)

variable {I : Type} [Finite I] {F : I → ℚ[X][X]} {d : I → ℕ} {N : α → ℕ}

def BadRoot (F : I → ℚ[X][X]) (n : ℕ) : Prop :=
  ∃ k : I, ∃ y : ℚ, eval y (fibre (F k) (n : ℚ)⁻¹) = 0

abbrev Branch (F : I → ℚ[X][X]) :=
  Σ k, {z : ℝ | (fibre (overReal (F k)) 0).IsRoot z}

theorem finite_branches (g : ∀ k, GoodLine (F k) (d k)) : Finite (Branch F) := by
  letI : ∀ k, Finite {z : ℝ | (fibre (overReal (F k)) 0).IsRoot z} := fun k =>
    (finite_setOf_isRoot (((g k).monic.map _).map _).ne_zero).to_subtype
  unfold Branch
  infer_instance

theorem bad_branch (g : ∀ k, GoodLine (F k) (d k)) (hN : Tendsto N U atTop)
    (h : ∀ᶠ i in U, BadRoot F (N i)) :
    ∃ b : Branch F, ∃ y : α → ℚ, Tendsto (fun a => (y a : ℝ)) U (𝓝 b.2.val) ∧
      ∀ᶠ a in U, eval (y a) (fibre (F b.1) (N a : ℚ)⁻¹) = 0 := by
  classical
  unfold BadRoot at h
  obtain ⟨k,hk⟩ := frequently_exists.mp h.frequently
  let P (a : α) (y : ℚ) := eval y (fibre (F k) (N a : ℚ)⁻¹) = 0
  let y (a : α) := Classical.epsilon (P a)
  have hy : ∀ᶠ a in U, P a (y a) :=
    (Ultrafilter.frequently_iff_eventually.mp hk).mono fun _ ha => Classical.epsilon_spec ha
  obtain ⟨z,hz,L⟩ := root_cluster (F := overReal (F k)) ((g k).monic.map _)
    (tendsto_inv_atTop_zero.comp (real_parameter hN)) (hy.mono fun _ ha => root_real ha)
  exact ⟨⟨k,z,hz⟩,y,L,hy⟩

/-- Along infinitely many terms of any progression of denominators,
all the equations are simultaneously free of rational roots. -/
theorem specialize_line (g : ∀ k, GoodLine (F k) (d k)) {M : ℕ} (hM : 0 < M) :
    ∃ᶠ n in atTop, ¬BadRoot F (M*n+1) := by
  by_contra! h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let t (a : ℕ) := M*a+1
  let v (i : ℕ) := M*i
  have ht : Tendsto t U atTop :=
    (tendsto_atTop_mono (g := t)
      (fun a => (Nat.le_mul_of_pos_left a hM).trans (Nat.le_succ _)) tendsto_id).mono_left
        (Ultrafilter.of_le _)
  have H (i : ℕ) : ∀ᶠ a in U, BadRoot F (t a + v i) := by
    have H' : Tendsto (fun a => a+i) U atTop :=
      (tendsto_atTop_mono (fun a => Nat.le_add_right a i) tendsto_id).mono_left
        (Ultrafilter.of_le _)
    filter_upwards [H'.eventually h] with a ha
    rwa [show t a + v i = M*(a+i)+1 from by unfold t v; ring]
  choose b y hy hr using fun i : ℕ =>
    bad_branch g (tendsto_atTop_mono (fun a => Nat.le_add_right (t a) (v i)) ht) (H i)
  letI := finite_branches g
  obtain ⟨c,hc⟩ := Finite.exists_infinite_fiber b
  obtain ⟨S,hS,hs⟩ := (Set.infinite_coe_iff.mp hc).exists_subset_card_eq (d c.1+1)
  have eq (i : ℕ) (hi : i ∈ S) : b i = c := hS hi
  refine (g c.1).no_cluster ht c.2.property S hs v
    (fun _ _ h => Nat.eq_of_mul_eq_mul_left hM h) y ?_ ?_
  · intro i hi
    rw [← eq i hi]
    exact hy i
  · intro i hi
    rw [← eq i hi]
    exact hr i

end
end ConjectureE.Hilbert
