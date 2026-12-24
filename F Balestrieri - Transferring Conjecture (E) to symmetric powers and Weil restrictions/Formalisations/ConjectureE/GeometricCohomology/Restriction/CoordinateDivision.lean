import ConjectureE.GeometricCohomology.Restriction.AnalyticDivision

/-! # Division by a local coordinate along a smooth divisor -/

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

theorem boxed_singleton (z : Vec n) : Boxed {z} := by
  intro x hx
  by_contra he
  obtain ⟨a,ha⟩ := Axis.separate (show x ≠ z from he)
  obtain ⟨u,hu,v,hv,h₁,h₂⟩ := hx a
  rw [Set.mem_singleton_iff] at hu hv
  subst u v
  exact ha (le_antisymm h₂ h₁)

theorem Axis.divide (a : Axis n) {D : Set (Vec n)} (hd : IsOpen D) {f : Vec n → ℂ}
    (hf : Hol (eucl (Vec n)) f D)
    (hz : ∀ x ∈ D, a.get x = 0 → f x = 0)
    {z : Vec n} (hx : z ∈ D) (ha : a.get z = 0) :
    ∃ V g, IsOpen V ∧ z ∈ V ∧ V ⊆ D ∧ Hol (eucl (Vec n)) g V ∧
      ∀ x ∈ V, f x = a.get x * g x := by
  have he : Within (fun x => (a.get x).re) {z} 0 :=
    ⟨z,rfl,z,rfl,by simp [ha]⟩
  obtain ⟨s,l,r,hs,hi,hl,hr,hm,h⟩ := rectangle_tube
    (boxed_singleton z) isCompact_singleton he hd
    (fun x h => (show x = z from h.1).symm ▸ hx)
  have h₀ : (0 : ℂ) ∈ Rect.inside l r := ⟨hl,hr,by simpa only [ha] using hm z rfl⟩
  have hol := Rect.hol_slope hs (fun x _ => a.hol_get x) hf a.cont_put
    a.put_horizontal a.put_vertical h h₀
  refine ⟨_,_,hs.inter ((Rect.inside_open _ _).preimage a.cont),⟨hi rfl,by
    rw [Set.mem_preimage,ha]; exact h₀⟩,?_,hol,?_⟩
  · intro x hx
    simpa only [a.put_get] using h x hx.1 _ (Rect.inside_rect hx.2)
  intro x hx
  have Z := hz _ (h x hx.1 0 (Rect.inside_rect h₀)) (a.get_put _ _)
  simpa only [sub_zero,smul_eq_mul,Function.comp_apply,a.put_get,Z] using
    (sub_smul_dslope (f ∘ a.put x) 0 (a.get x)).symm

/-- A function which is one of the local holomorphic coordinates. -/
def Coordinate (A : Arcs M) (u : M → ℂ) (x : M) : Prop :=
  ∃ (n : ℕ) (e : OpenPartialHomeomorph (Vec n) M) (a : Axis n), Chart A e ∧ x ∈ e.target ∧
    ∀ᶠ y in 𝓝 x, u y = a.get (e.symm y)

namespace Coordinate

variable {u : M → ℂ}

theorem fresh (h : Coordinate A u x) (hx : u x = 0) : ∃ᶠ y in 𝓝 x, u y ≠ 0 := by
  obtain ⟨_,e,a,_,he,hv⟩ := h
  let z := e.symm x
  have hz : z ∈ e.source := e.map_target he
  have h₀ : a.put z 0 = z := by rw [← hx,hv.self_of_nhds]; exact a.put_get _
  have ht := ((a.put_vertical z 0).cont.tendsto)
  rw [h₀] at ht
  have hw := (e.continuousAt hz).tendsto.comp ht
  rw [show e z = x from e.right_inv he] at hw
  by_contra! h
  have hu : ∀ᶠ w in 𝓝 (0 : ℂ), w = 0 := by
    filter_upwards [ht.eventually (e.open_source.eventually_mem hz),
      hw.eventually hv,hw.eventually h] with w hs hm hn
    rw [hm,Function.comp_apply,e.left_inv hs,a.get_put] at hn
    exact hn
  obtain ⟨w,hw,hne⟩ := ((hu.filter_mono (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).and
    self_mem_nhdsWithin).exists
  exact hne hw

theorem divide (h : Coordinate A u x) (hx : u x = 0) (ho : IsOpen s) (hs : x ∈ s)
    {f : M → ℂ} (hf : Hol A f s) (hz : ∀ y ∈ s, u y = 0 → f y = 0) :
    ∃ V g, IsOpen V ∧ x ∈ V ∧ V ⊆ s ∧ Hol A g V ∧ ∀ y ∈ V, f y = u y * g y := by
  obtain ⟨n,e,a,hc,he,hv⟩ := h
  obtain ⟨W,hw,ow,iw⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hs) hv)
  let D := e.source ∩ e ⁻¹' W
  have hd : IsOpen D := e.continuousOn.isOpen_inter_preimage e.open_source ow
  have heq z (hz : z ∈ D) : u (e z) = a.get z := by
    have H : u (e z) = a.get (e.symm (e z)) := (hw hz.2).2
    rw [e.left_inv hz.1] at H
    exact H
  have hg : Hol (eucl (Vec n)) (f ∘ e) D :=
    hf.comp (fun z hz => hc.forward _ hz.1) (fun _ hz => (hw hz.2).1)
  have hi : e.symm x ∈ D := ⟨e.map_target he,by rw [Set.mem_preimage,e.right_inv he]; exact iw⟩
  obtain ⟨V,g,oV,iV,hV,hg',hg''⟩ := a.divide hd hg (fun z hy h =>
    hz _ (hw hy.2).1 ((heq _ hy).trans h)) hi (hv.self_of_nhds.symm.trans hx)
  let U := e.target ∩ e.symm ⁻¹' V
  have H (y) (hy : y ∈ U) : y ∈ W := by
    have H' : e (e.symm y) ∈ W := (hV hy.2).2
    rwa [e.right_inv hy.1] at H'
  refine ⟨U,g ∘ e.symm,e.symm.continuousOn.isOpen_inter_preimage e.open_target oV,⟨he,iV⟩,
    fun _ hy => (hw (H _ hy)).1,hg'.comp (fun _ hy => hc.backward _ hy.1) (fun _ hy => hy.2),?_⟩
  intro y hy
  have H' := hg'' _ hy.2
  rw [Function.comp_apply,e.right_inv hy.1] at H'
  rw [show u y = a.get (e.symm y) from (hw (H _ hy)).2]
  exact H'

end Coordinate

theorem fresh_of_coordinate {u : M → ℂ} (h : HolAt A u x) (hc : u x = 0 → Coordinate A u x) :
    ∃ᶠ y in 𝓝 x, u y ≠ 0 := by
  by_cases hx : u x = 0
  · exact (hc hx).fresh hx
  exact (h.cont.eventually_ne hx).frequently

theorem divide_on {u f : M → ℂ} (ho : IsOpen s) (hu : Hol A u s)
    (hc : ∀ x ∈ s, u x = 0 → Coordinate A u x)
    (hf : Hol A f s) (hz : ∀ x ∈ s, u x = 0 → f x = 0) :
    ∃ g, Hol A g s ∧ ∀ x ∈ s, f x = u x * g x := by
  classical
  have H (x : M) : ∃ V g, x ∈ s → IsOpen V ∧ x ∈ V ∧ V ⊆ s ∧ Hol A g V ∧
      ∀ y ∈ V, f y = u y * g y := by
    by_cases hx : x ∈ s
    · by_cases he : u x = 0
      · obtain ⟨V,g,h⟩ := (hc x hx he).divide he ho hx hf hz
        exact ⟨V,g,fun _ => h⟩
      refine ⟨s ∩ u ⁻¹' ({0}ᶜ : Set ℂ),fun y => f y / u y,fun _ =>
        ⟨hu.continuousOn.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl,
          ⟨hx,he⟩,Set.inter_subset_left,fun y hy => (hf _ hy.1).div (hu _ hy.1) hy.2,?_⟩⟩
      exact fun _ hy => (mul_div_cancel₀ _ (show u _ ≠ 0 from hy.2)).symm
    exact ⟨∅,0,fun h => (hx h).elim⟩
  choose V g h using H
  refine ⟨fun x => g x x,?_,fun x hx => (h x hx).2.2.2.2 x (h x hx).2.1⟩
  intro x hx
  obtain ⟨o,i,k,hg,e⟩ := h x hx
  apply (hg _ i).congr
  filter_upwards [o.mem_nhds i] with y hy
  obtain ⟨p,j,_,hq,t⟩ := h y (k hy)
  refine tendsto_nhds_unique_of_frequently_eq (hg _ hy).cont (hq _ j).cont ?_
  exact ((fresh_of_coordinate (hu y (k hy)) (hc y (k hy))).and_eventually
    ((o.eventually_mem hy).and (p.eventually_mem j))).mono fun z hz =>
      mul_left_cancel₀ hz.1 ((e z hz.2.1).symm.trans (t z hz.2.2))

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
