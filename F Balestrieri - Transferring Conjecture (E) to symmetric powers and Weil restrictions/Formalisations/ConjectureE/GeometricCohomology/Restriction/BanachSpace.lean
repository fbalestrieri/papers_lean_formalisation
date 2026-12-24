import ConjectureE.GeometricCohomology.Restriction.Montel

/-! # Banach spaces of analytic functions on compacta -/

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

variable {A : Arcs M} {K L : Set M} {ι : Type}

open Classical in
def off (f : C(K,ℂ)) (x : M) : ℂ := if h : x ∈ K then f ⟨x,h⟩ else 0

theorem off_apply (f : C(K,ℂ)) (hx : x ∈ K) : off f x = f ⟨x,hx⟩ := by
  simp [off,hx]

theorem off_continuous (f : C(K,ℂ)) : ContinuousOn (off f) K := by
  apply continuousOn_iff_continuous_restrict.mpr
  rw [show K.restrict (off f) = f from funext (fun x => off_apply _ x.2)]
  exact f.continuous

theorem off_hol [CompactSpace K] {p : Filter ι} [p.NeBot] {f : ι → C(K,ℂ)} {g : C(K,ℂ)}
    (hf : ∀ i, Hol A (off (f i)) (interior K)) (h : Tendsto f p (𝓝 g)) :
    Hol A (off g) (interior K) := by
  intro x hx
  refine ⟨(off_continuous g).continuousAt (mem_interior_iff_mem_nhds.mp hx),?_⟩
  rintro c z hc rfl
  have he := (A.nearby hc).and ((A.cont hc).eventually (isOpen_interior.eventually_mem hx))
  obtain ⟨s,hs,ho,hz⟩ := _root_.mem_nhds_iff.mp he
  have hu : TendstoUniformlyOn (fun i => off (f i) ∘ c) (off g ∘ c) p s := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp h) ε hε] with i hi w hw
    have hw' : c w ∈ K := interior_subset (hs hw).2
    rw [Function.comp_apply,Function.comp_apply,off_apply _ hw',off_apply _ hw']
    exact hi _
  exact (hu.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall
    (fun i w hw => ((hf i _ (hs hw).2).analytic (hs hw).1 rfl).differentiableAt.differentiableWithinAt))
      ho).analyticAt (ho.mem_nhds hz)

/-- Continuous functions on a compact set which are analytic on its interior. -/
def space (A : Arcs M) (K : Set M) : Submodule ℂ C(K,ℂ) where
  carrier := {f | Hol A (off f) (interior K)}
  add_mem' {f g} h k := Hol.congr (Hol.add h k) isOpen_interior fun _ hx => by
    rw [Pi.add_apply,off_apply _ (interior_subset hx),off_apply _ (interior_subset hx),
      off_apply _ (interior_subset hx)]
    rfl
  smul_mem' a f h := Hol.congr (Hol.smul h a) isOpen_interior fun _ hx => by
    rw [Pi.smul_apply,off_apply _ (interior_subset hx),off_apply _ (interior_subset hx)]
    rfl
  zero_mem' := Hol.congr (hol_const 0) isOpen_interior fun _ hx => by
    rw [off_apply _ (interior_subset hx)]
    rfl

theorem space_closed (A : Arcs M) (K : Set M) [CompactSpace K] :
    IsClosed (space A K : Set C(K,ℂ)) := by
  apply isClosed_of_closure_subset
  intro f hf
  obtain ⟨g,hg,h⟩ := mem_closure_iff_seq_limit.mp hf
  exact off_hol hg h

instance (A : Arcs M) (K : Set M) [CompactSpace K] : CompleteSpace (space A K) :=
  @IsClosed.completeSpace_coe _ _ _ _ (space_closed A K)

namespace space

def ev (f : space A K) := off f.val

theorem val (f : space A K) (hx : x ∈ K) : ev f x = f.val ⟨x,hx⟩ :=
  off_apply _ hx

theorem hol (f : space A K) : Hol A (ev f) (interior K) := f.2

theorem cont (f : space A K) : ContinuousOn (ev f) K := off_continuous _

theorem ext {f g : space A K} (h : ∀ x ∈ K, ev f x = ev g x) : f = g := by
  apply Subtype.ext
  exact ContinuousMap.ext fun x => (val f x.2).symm.trans ((h _ x.2).trans (val g x.2))

theorem add (f g : space A K) (hx : x ∈ K) : ev (f + g) x = ev f x + ev g x := by
  rw [val _ hx,val _ hx,val _ hx]
  rfl

theorem smul (a : ℂ) (f : space A K) (hx : x ∈ K) : ev (a • f) x = a * ev f x := by
  rw [val _ hx,val _ hx]
  rfl

theorem zero (hx : x ∈ K) : ev (0 : space A K) x = 0 := by
  rw [val _ hx]
  rfl

def lift (f : M → ℂ) (h : ContinuousOn f K) (k : Hol A f (interior K)) : space A K :=
  ⟨⟨_,h.restrict⟩,k.congr isOpen_interior fun _ hx => (off_apply (⟨_,h.restrict⟩ : C(K,ℂ))
    (interior_subset hx)).symm⟩

theorem lift_apply {f : M → ℂ} {h : ContinuousOn f K} {k : Hol A f (interior K)}
    (hx : x ∈ K) : ev (lift f h k) x = f x := val (lift f h k) hx

variable [CompactSpace K]

theorem norm_ev (f : space A K) (hx : x ∈ K) : ‖ev f x‖ ≤ ‖f‖ := by
  rw [val _ hx]
  exact ContinuousMap.norm_coe_le_norm _ _

theorem norm_le {r : ℝ} (f : space A K) (hr : 0 ≤ r) (h : ∀ x ∈ K, ‖ev f x‖ ≤ r) :
    ‖f‖ ≤ r := by
  apply (ContinuousMap.norm_le f.val hr).mpr
  intro x
  rw [← val _ x.2]
  exact h _ x.2

omit [CompactSpace K] in
theorem continuous_ev (A : Arcs M) (hx : x ∈ K) :
    Continuous (fun f : space A K => ev f x) := by
  simp only [val _ hx]
  fun_prop

theorem compact (h : Modelled A n) (hl : K ⊆ interior L)
    {r : ℝ} (S : Set (space A K))
    (H : ∀ u ∈ S, ∃ f, Hol A f (interior L) ∧ (∀ z ∈ interior L, ‖f z‖ ≤ r) ∧
      ∀ x ∈ K, ev u x = f x) : IsCompact (closure S) := by
  let i : space A K → C(K,ℂ) := Subtype.val
  have he : IsClosedEmbedding i := IsClosedEmbedding.subtypeVal (space_closed A K)
  rw [he.isEmbedding.isCompact_iff]
  refine IsCompact.of_isClosed_subset (s := closure (i '' S))
    (montel h isOpen_interior Subtype.val continuous_subtype_val
      (fun x : K => hl x.2) (b := r) _ ?_)
    (he.isClosedMap _ isClosed_closure) (image_closure_subset_closure_image he.continuous)
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨f,hf,hb,hg⟩ := H u hu
  exact ⟨_,hf,hb,fun x => (val u x.2).symm.trans (hg x x.2)⟩

end space

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
