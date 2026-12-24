import ConjectureE.GeometricCohomology.Restriction.CoordinateDivision

/-! # Retractions onto a smooth hyperplane section -/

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

variable {A : Arcs M} {B : Arcs N} {ι κ J : Type}

theorem Coordinate.retract {u : M → ℂ} (h : Coordinate A u x) (hx : u x = 0)
    (hs : s ∈ 𝓝 x) :
    ∃ (V : Set M) (p : M → M), IsOpen V ∧ x ∈ V ∧ V ⊆ s ∧
      (∀ y ∈ V, MapAt A A p y) ∧ (∀ y ∈ V, u y = 0 → p y = y) ∧
      ∀ y ∈ V, p y ∈ V ∧ u (p y) = 0 := by
  obtain ⟨n,e,a,hc,he,hv⟩ := h
  obtain ⟨W,hw,ow,iw⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (inter_mem (e.open_target.mem_nhds he) hs) hv)
  have ht : W ⊆ e.target := fun _ h => (hw h).1.1
  have H (y) (hy : y ∈ W) : u y = a.get (e.symm y) := (hw hy).2
  let D := e.source ∩ e ⁻¹' W
  have hd : IsOpen D := e.continuousOn.isOpen_inter_preimage e.open_source ow
  let b := fun y => a.put (e.symm y) 0
  let p := e ∘ b
  let V := W ∩ b ⁻¹' D
  have hb (y) (hy : y ∈ W) : MapAt A (eucl (Vec n)) b y :=
    MapAt.comp (f := e.symm) (g := fun z => a.put z 0)
      (a.put_horizontal _ _) (hc.backward _ (ht hy))
  have oV : IsOpen V := ContinuousOn.isOpen_inter_preimage
    (f := b) (fun y hy => (hb y hy).cont.continuousWithinAt) ow hd
  have hz (y) (hy : y ∈ W) (he : u y = 0) : b y = e.symm y := by
    dsimp only [b]
    rw [← he,H _ hy,a.put_get]
  refine ⟨V,p,oV,⟨iw,?_⟩,fun _ hy => (hw hy.1).1.2,
    fun _ hy => (hc.forward _ hy.2.1).comp (hb _ hy.1),?_,?_⟩
  · rw [Set.mem_preimage,hz _ iw hx]
    exact ⟨e.map_target he,by rw [Set.mem_preimage,e.right_inv he]; exact iw⟩
  · intro y hy he
    change e (b y) = _
    rw [hz _ hy.1 he,e.right_inv (ht hy.1)]
  intro y hy
  have hp : p y ∈ W := hy.2.2
  have hp' : e.symm (p y) = b y := e.left_inv hy.2.1
  have he : u (p y) = 0 := by rw [H _ hp,hp']; exact a.get_put _ _
  refine ⟨⟨hp,?_⟩,he⟩
  rw [Set.mem_preimage,hz _ hp he,hp']
  exact hy.2

structure Embedded (j : Arrow B A) : Prop where
  embedding : IsEmbedding j.map
  reflect : ∀ {c z}, A.good (j.map ∘ c) z → B.good c z

variable {j : Arrow B A}

theorem Embedded.lift (h : Embedded j) {p : M → N}
    (hp : MapAt A A (j.map ∘ p) x) : MapAt A B p x :=
  ⟨h.embedding.isInducing.continuousAt_iff.mpr hp.cont,
    fun hc he => h.reflect (hp.arc hc he)⟩

theorem Embedded.extend_local (h : Embedded j) {u : M → ℂ}
    (hu : Hol A u s) (hv : ∀ y ∈ s, u y = 0 ↔ y ∈ Set.range j.map)
    (hx : x ∈ s) (ho : IsOpen s) (hc : u x = 0 → Coordinate A u x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ s ∧ ∀ f, Hol B f (j.map ⁻¹' V) →
      ∃ g, Hol A g V ∧ ∀ y, j.map y ∈ V → g (j.map y) = f y := by
  by_cases he : u x = 0
  · obtain ⟨V,p,oV,iV,hV,hp,he,hz⟩ := (hc he).retract he (ho.mem_nhds hx)
    have H y (hy : y ∈ V) : p y ∈ Set.range j.map :=
      (hv _ (hV (hz _ hy).1)).mp (hz _ hy).2
    have H' (y) : ∃ t, y ∈ V → j.map t = p y := by
      by_cases hy : y ∈ V
      · obtain ⟨t,ht⟩ := H y hy
        exact ⟨t,fun _ => ht⟩
      exact ⟨(H x iV).choose,fun hi => (hy hi).elim⟩
    choose q hq using H'
    refine ⟨V,oV,iV,hV,fun f hf => ⟨f ∘ q,?_,?_⟩⟩
    · refine hf.comp (fun y hy => h.lift ((hp y hy).congr ?_)) ?_
      · filter_upwards [oV.mem_nhds hy] with z hz
        exact (hq _ hz).symm
      intro y hy
      rw [Set.mem_preimage,hq y hy]
      exact (hz _ hy).1
    intro y hy
    have e : q (j.map y) = y := h.embedding.injective
      ((hq _ hy).trans (he _ hy ((hv _ (hV hy)).mpr ⟨y,rfl⟩)))
    rw [Function.comp_apply,e]
  refine ⟨s ∩ u ⁻¹' ({0}ᶜ : Set ℂ),
    hu.continuousOn.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl,
    ⟨hx,he⟩,Set.inter_subset_left,fun f _ => ⟨_,hol_const 0,fun y hy => ?_⟩⟩
  exact (hy.2 ((hv _ hy.1).mpr ⟨y,rfl⟩)).elim

structure Transverse (T : Twist A ι) (j : Arrow B A) (u : ι → M → ℂ) : Prop where
  embedding : Embedded j
  hol : ∀ i, Hol A (u i) (T.U i)
  transform : ∀ i b x, x ∈ T.U i → x ∈ T.U b → u i x = T.h i b x * u b x
  vanish : ∀ i x, x ∈ T.U i → (u i x = 0 ↔ x ∈ Set.range j.map)
  coord : ∀ i x, x ∈ T.U i → u i x = 0 → Coordinate A (u i) x

variable {T : Twist A ι} {u : ι → M → ℂ}

theorem Transverse.adapt (h : Transverse T j u) :
    ∃ R : Refinement T.U M, Nonempty (Adapted (T.refineTo R) j) := by
  choose i hi using T.covered
  choose V oV iV hV hF using fun x => h.embedding.extend_local
    (h.hol (i x)) (h.vanish (i x)) (hi x) (T.opened _) (h.coord _ x (hi x))
  let R : Refinement T.U M :=
    ⟨V,oV,fun x => ⟨x,iV x⟩,i,hV⟩
  refine ⟨R,⟨⟨fun x => u (i x),fun x => (h.hol _).mono (hV x),
    fun x y z hx hy => h.transform _ _ _ (hV x hx) (hV y hy),
    fun x y hy => (h.vanish _ _ (hV x hy)).mpr ⟨y,rfl⟩,
    fun x y hy => fresh_of_coordinate (h.hol _ _ (hV x hy)) (h.coord _ _ (hV x hy)),
    ?_,hF⟩⟩⟩
  intro x D hd ho f hf hz
  have H := hd.trans (hV x)
  refine divide_on ho ((h.hol _).mono H) (fun y hy => h.coord _ _ (H hy)) hf ?_
  intro y hy he
  obtain ⟨z,rfl⟩ := (h.vanish _ y (H hy)).mp he
  exact hz z hy

theorem Transverse.grow [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
    (h : Transverse T j u) (a : Modelled A n) (b : Modelled B m)
    (ih : ∀ {J : Type} (R : Refinement T.U J), ((T.refineTo R).pull j).Growing) :
    T.Growing := by
  obtain ⟨R,⟨d⟩⟩ := h.adapt
  exact Twist.grow_of_refine a R (Twist.grow d a b (ih R))

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
