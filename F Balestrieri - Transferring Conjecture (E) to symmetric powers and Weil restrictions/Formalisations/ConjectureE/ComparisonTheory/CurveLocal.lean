import ConjectureE.ComparisonTheory.CurveGlue
import ConjectureE.ComparisonTheory.CurveExponential

/-! # Local extension over an ordinary or ramified point -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision Lefschetz
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

variable {K : Type} [CommRing K] {n : ℕ} {X Y Z : TopCat.{0}}
    {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

variable {S T : TopCat.{0}}

def ZeroNear (j : T ⟶ Y) (a : Singular T K n) (y : Y) : Prop :=
  ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
    ∀ {V : TopCat.{0}} (g : V ⟶ T), (∀ v, j (g v) ∈ U) → restrict g K n a = 0

theorem ordinary [StronglyLocallyContractibleSpace S]
    {i : S ⟶ X} {j : T ⟶ Y} {f : T ⟶ S} {g : Y ⟶ X} (hi : IsOpenEmbedding i)
    (he : ∀ t, g (j t) = i (f t)) {y : Y} (hy : g y ∈ Set.range i)
    (a : Singular S K 1) : ZeroNear j (restrict f K 1 a) y := by
  obtain ⟨x,hx⟩ := hy
  obtain ⟨V,⟨hv,hc⟩,_⟩ := (StronglyLocallyContractibleSpace.contractible_basis x).mem_iff.mp
    (Filter.univ_mem : Set.univ ∈ 𝓝 x)
  refine ⟨g ⁻¹' (i '' interior V),(hi.isOpenMap _ isOpen_interior).preimage g.hom.continuous,
    ⟨x,mem_interior_iff_mem_nhds.mpr hv,hx⟩,?_⟩
  intro B k hk
  have H (b : B) : f (k b) ∈ V := by
    obtain ⟨t,ht,he'⟩ := hk b
    exact hi.injective (he'.trans (he _)) ▸ interior_subset ht
  let l : B ⟶ space V := TopCat.ofHom ⟨fun b => ⟨f (k b),H b⟩,
    (f.hom.continuous.comp k.hom.continuous).subtype_mk _⟩
  haveI := contractible_zero (space V) K 0
  rw [← restrict_comp,show k ≫ f = l ≫ embed V from rfl,restrict_comp,
    Subsingleton.elim (restrict (embed V) K 1 a) 0,map_zero]

theorem puncture_chart [T1Space X] {i : S ⟶ X} (hi : IsEmbedding i)
    (hf : (Set.range i)ᶜ.Finite)
    {x : X} {D : OpenPartialHomeomorph X ℂ} (hx : x ∈ D.source) (hD : D x = 0) :
    ∃ (r : ℝ), 0 < r ∧ ∃ k : space (punctured r) ⟶ S,
      ∀ z, i (k z) = D.symm z.val := by
  have h₀ : (0 : ℂ) ∈ D.target := hD ▸ D.map_source hx
  let W := (Set.range i)ᶜ \ {x}
  have hw : IsClosed W := (hf.subset Set.diff_subset).isClosed
  have hm : D.symm 0 ∈ Wᶜ := by
    rw [← hD,D.left_inv hx]
    exact fun h => h.2 rfl
  have h : D.target ∩ D.symm ⁻¹' Wᶜ ∈ 𝓝 (0 : ℂ) :=
    inter_mem (D.open_target.mem_nhds h₀)
      ((D.symm.continuousAt h₀).preimage_mem_nhds (hw.isOpen_compl.mem_nhds hm))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp h
  have ht (z : punctured r) : z.val ∈ D.target ∩ D.symm ⁻¹' Wᶜ :=
    h (by rw [Metric.mem_ball,dist_zero_right]; exact z.property.2)
  have he (z : punctured r) : D.symm z.val ∈ Set.range i := by
    by_contra hn
    refine (ht z).2 ⟨hn,fun h => z.property.1 ?_⟩
    exact (D.right_inv (ht z).1).symm.trans ((congrArg D (show D.symm z.val = x from h)).trans hD)
  choose k hk using he
  have hc : Continuous k := hi.continuous_iff.mpr (by
    rw [show (i ∘ k) = D.symm ∘ Subtype.val from funext hk]
    exact D.symm.continuousOn.comp_continuous continuous_subtype_val (fun z => (ht z).1))
  exact ⟨r,hr,TopCat.ofHom ⟨k,hc⟩,hk⟩

theorem ramified [T1Space X] {i : S ⟶ X} {j : T ⟶ Y} {f : T ⟶ S} {g : Y ⟶ X}
    (hi : IsEmbedding i) (hf : (Set.range i)ᶜ.Finite)
    (he : ∀ t, g (j t) = i (f t)) {y : Y} (hy : g y ∉ Set.range i)
    {D : OpenPartialHomeomorph X ℂ} (hx : g y ∈ D.source) (hD : D (g y) = 0)
    (hn : 0 < n) (t : T → ℂ) (ht : Continuous t) (hpow : ∀ v, D (i (f v)) = t v ^ n)
    (a : Singular S (ZMod n) 1) : ZeroNear j (restrict f (ZMod n) 1 a) y := by
  obtain ⟨r,hr,l,hl⟩ := puncture_chart hi hf hx hD
  let U := D.source ∩ D ⁻¹' Metric.ball 0 r
  have ho : IsOpen U := D.isOpen_inter_preimage Metric.isOpen_ball
  refine ⟨g ⁻¹' U,ho.preimage g.hom.continuous,⟨hx,?_⟩,?_⟩
  · rw [Set.mem_preimage,hD]
    exact Metric.mem_ball_self hr
  intro V k hk
  have H (v : V) : i (f (k v)) ∈ U := (he _ ▸ (show g (j (k v)) ∈ U from hk v))
  have h (v : V) : t (k v) ∈ rootsAbove r n := by
    change t (k v) ^ n ∈ punctured r
    rw [← hpow]
    refine ⟨fun e => hy ⟨f (k v),D.injOn (H v).1 hx (e.trans hD.symm)⟩,?_⟩
    have H' : D (i (f (k v))) ∈ Metric.ball 0 r := (H v).2
    rwa [Metric.mem_ball,dist_zero_right] at H'
  let u : V ⟶ space (rootsAbove r n) :=
    TopCat.ofHom ⟨fun v => ⟨t (k v),h v⟩,(ht.comp k.hom.continuous).subtype_mk _⟩
  have e : k ≫ f = u ≫ powerMap r n ≫ l := by
    ext v
    apply hi.injective
    refine Eq.trans ?_ (hl (powerMap r n (u v))).symm
    change i (f (k v)) = D.symm (t (k v) ^ n)
    rw [← hpow,D.left_inv (H v).1]
  rw [← restrict_comp,e,restrict_comp,restrict_comp,power_zero hr hn,map_zero]

end
end ConjectureE.ComparisonTheory.Curve
