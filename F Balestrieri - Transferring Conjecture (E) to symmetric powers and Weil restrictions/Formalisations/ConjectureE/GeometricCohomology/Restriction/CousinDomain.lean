import ConjectureE.GeometricCohomology.Restriction.CousinBox

/-! # Compact coordinate neighbourhoods with the additive Cousin property -/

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

variable {A : Arcs M}
    {e : OpenPartialHomeomorph (Vec n) M} {K : Set (Vec n)}

theorem small_box (x : Vec n) {U : Set (Vec n)} (hx : U ∈ 𝓝 x) :
    ∃ K : Set (Vec n), K ∈ 𝓝 x ∧ K ⊆ U ∧ IsCompact K ∧ Boxed K := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hx
  let L (a : Axis n) := (a.get x).re - r/3
  let R (a : Axis n) := (a.get x).re + r/3
  let D (a : Axis n) := (fun z => (a.get z).re) ⁻¹' Set.Icc (L a) (R a)
  let K := ⋂ a, D a
  have hc : IsClosed K := isClosed_iInter fun a =>
    isClosed_Icc.preimage (continuous_re.comp a.cont)
  have he : K ⊆ closedBall x (2*(r/3)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have H (a : Axis n) : |(a.get y).re - (a.get x).re| ≤ r/3 := by
      have h' : (a.get y).re ∈ Set.Icc (L a) (R a) := Set.mem_iInter.mp hy a
      unfold L R at h'
      rw [Set.mem_Icc] at h'
      rw [abs_le]
      constructor <;> linarith
    have h₁ : |(y i).re - (x i).re| ≤ r/3 := H ⟨i,false⟩
    have h₂ : |(y i).im - (x i).im| ≤ r/3 := by
      rw [abs_sub_comm]
      simpa [Axis.get,sub_eq_add_neg,add_comm] using H ⟨i,true⟩
    rw [Pi.sub_apply]
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im]
    linarith
  refine ⟨K,?_,he.trans ((closedBall_subset_ball (by linarith : 2*(r/3)<r)).trans h),
    (isCompact_closedBall _ _).of_isClosed_subset hc he,?_⟩
  · apply Filter.iInter_mem.mpr
    intro a
    exact (continuous_re.comp a.cont).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (show L a < (a.get x).re by unfold L; linarith)
        (show (a.get x).re < R a by unfold R; linarith))
  intro y hy
  apply Set.mem_iInter.mpr
  intro a
  obtain ⟨v,hv,w,hw,h₁,h₂⟩ := hy a
  exact ⟨(Set.mem_iInter.mp hv a).1.trans h₁,h₂.trans (Set.mem_iInter.mp hw a).2⟩

structure Chart (A : Arcs M) (e : OpenPartialHomeomorph (Vec n) M) : Prop where
  forward : ∀ z ∈ e.source, MapAt (eucl (Vec n)) A e z
  backward : ∀ x ∈ e.target, MapAt A (eucl (Vec n)) e.symm x

def Modelled (A : Arcs M) (n : ℕ) : Prop :=
  ∀ x : M, ∃ e : OpenPartialHomeomorph (Vec n) M, Chart A e ∧ x ∈ e.target

def CousinDomain (A : Arcs M) (K : Set M) : Prop :=
  ∀ {ι : Type} (U : ι → Set M) (c : ι → ι → M → ℂ),
    (∀ i, IsOpen (U i)) → (∀ i j, Hol A (c i j) (U i ∩ U j)) →
    (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → c i j x + c j k x = c i k x) →
    K ⊆ ⋃ i, U i → Cousin.Solvable A U c K

theorem Chart.domain (he : Chart A e) (hk : IsCompact K) (hb : Boxed K) (hi : K ⊆ e.source) :
    CousinDomain A (e '' K) := by
  intro ι U c ho hh hc hu
  let V (i) := e.source ∩ e ⁻¹' U i
  have hv (i) : IsOpen (V i) := e.continuousOn.isOpen_inter_preimage e.open_source (ho _)
  have h₁ (i j) : Hol (eucl (Vec n)) (c i j ∘ e) (V i ∩ V j) :=
    (hh _ _).comp (fun x hx => he.forward _ hx.1.1) (fun x hx => ⟨hx.1.2,hx.2.2⟩)
  have h₂ : K ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp (hu ⟨x,hx,rfl⟩)
    exact Set.mem_iUnion.mpr ⟨i,hi hx,hi'⟩
  obtain ⟨D,f,i,h⟩ := Cousin.box hk hb hv h₁
    (fun i j k x hi hj hk => hc _ _ _ _ hi.2 hj.2 hk.2) h₂
  let W := e.target ∩ e.symm ⁻¹' D
  have H (x) (hx : x ∈ W) (j) (hj : x ∈ U j) : e.symm x ∈ V j :=
    ⟨e.map_target hx.1,by rw [Set.mem_preimage,e.right_inv hx.1]; exact hj⟩
  refine ⟨W,fun i => f i ∘ e.symm,?_,
    e.symm.continuousOn.isOpen_inter_preimage e.open_target h.opened,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨e.map_source (hi hx),by rw [Set.mem_preimage,e.left_inv (hi hx)]; exact i hx⟩
  · intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (h.covered hx.2)
    have h' : e (e.symm x) ∈ U j := hj.2
    rw [e.right_inv hx.1] at h'
    exact Set.mem_iUnion.mpr ⟨j,h'⟩
  · exact fun j => (h.hol j).comp (fun x hx => he.backward x hx.1.1)
      (fun x hx => ⟨hx.1.2,H x hx.1 j hx.2⟩)
  intro j k x hx hj hk
  have ht := h.value j k _ hx.2 (H x hx j hj) (H x hx k hk)
  rw [Function.comp_apply,e.right_inv hx.1] at ht
  exact ht

theorem Modelled.small (h : Modelled A n) (x : M) (hs : s ∈ 𝓝 x) :
    ∃ K : Set M, K ∈ 𝓝 x ∧ K ⊆ s ∧ IsCompact K ∧ CousinDomain A K := by
  obtain ⟨e,he,hx⟩ := h x
  have hn := e.map_target hx
  obtain ⟨K,hK,hi,hk,hb⟩ := small_box (e.symm x)
    (inter_mem (e.open_source.mem_nhds hn)
      ((e.continuousAt hn).preimage_mem_nhds (show s ∈ 𝓝 (e (e.symm x)) by
        rwa [e.right_inv hx])))
  have h' := hi.trans Set.inter_subset_left
  exact ⟨_,by simpa only [e.right_inv hx] using e.image_mem_nhds hn hK,
    Set.image_subset_iff.mpr (hi.trans Set.inter_subset_right),hk.image_of_continuousOn
      (e.continuousOn.mono h'),he.domain hk hb h'⟩

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
