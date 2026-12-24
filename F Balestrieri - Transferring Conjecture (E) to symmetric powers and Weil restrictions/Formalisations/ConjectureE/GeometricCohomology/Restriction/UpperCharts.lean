import ConjectureE.GeometricCohomology.Restriction.ConvexExterior

/-! # Restricting an upper-slice calculation in coordinates -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Weak
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

variable {A B D : Set X}

open Support
variable {P Q R : Set X}

open Filter Topology
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : X → ℝ} {x : X}

theorem good_homeo {B : Set Y} (h : A ≃ₜ B) (ha : GoodPair A K) : GoodPair B K := by
  let f : space A ⟶ space B := TopCat.ofHom ⟨h,h.continuous⟩
  let g : space B ⟶ space A := TopCat.ofHom ⟨h.symm,h.symm.continuous⟩
  have he : g ≫ f = 𝟙 _ := by ext y; exact congrArg Subtype.val (h.apply_symm_apply y)
  exact good_of_retraction f g (by rw [he]; exact ContinuousMap.Homotopy.refl _) ha

theorem good_subtype (A : Set X) (h : GoodPair (A ∩ P) K) :
    GoodPair (Y := space A) ((Support.sub A) ⁻¹' P) K := by
  let e : (A ∩ P : Set X) ≃ₜ ((Support.sub A) ⁻¹' P) :=
    { toFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      invFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact good_homeo e h

def UpperAt (A : Set X) (F : X → ℝ) (K : Type) [CommRing K] (x : X) : Prop :=
  ∀ U, IsOpen U → x ∈ U →
    ∃ (Y : TopCat.{0}) (_ : ContractibleSpace Y) (f : Y ⟶ X),
      Topology.IsOpenEmbedding f ∧ x ∈ Set.range f ∧ Set.range f ⊆ A ∩ U ∧
        ∃ s > F x, ∀ t, F x ≤ t → t < s → GoodPair {y | t < F (f y)} K

def SmallUpper (f : M → ℝ) (K : Type) [CommRing K] : Prop :=
  ∀ U ∈ 𝓝 (0 : M), ∃ V : Set M, IsOpen V ∧ 0 ∈ V ∧ V ⊆ U ∧ ContractibleSpace V ∧
    ∃ s > f 0, ∀ t, f 0 ≤ t → t < s →
      GoodPair (Y := TopCat.of M) (V ∩ {y | t < f y}) K

omit [NormedSpace ℝ M] in
theorem upper_chart (ha : IsOpen A) (hx : x ∈ A)
    (e : OpenPartialHomeomorph M X) (h : 0 ∈ e.source) (he : e 0 = x)
    (hs : SmallUpper (F ∘ e) K) : UpperAt A F K x := by
  subst x
  intro U hU hu
  obtain ⟨V,hV,hv,i,hc,s,hs,ht⟩ := hs (e.source ∩ e ⁻¹' (A ∩ U))
    (inter_mem (e.open_source.mem_nhds h)
      ((e.continuousAt h).preimage_mem_nhds ((ha.inter hU).mem_nhds ⟨hx,hu⟩)))
  have j := i.trans Set.inter_subset_left
  let f : space V ⟶ X := TopCat.ofHom ⟨e.source.restrict e ∘ Set.inclusion j,
    e.isOpenEmbedding_restrict.continuous.comp (incl j).hom.continuous⟩
  refine ⟨space V,hc,f,e.isOpenEmbedding_restrict.comp (incl_open j hV),⟨⟨0,hv⟩,rfl⟩,?_,s,hs,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact (i y.property).2
  exact fun t a b => good_subtype (X := TopCat.of M) V (ht t a b)

theorem SmallUpper.linear {f : M → ℝ} (L : M →L[ℝ] ℝ) (v : M) (hv : L v = 1)
    (hf : ∀ᶠ p in 𝓝 (0 : M), f p = f 0 + L p) (K : Type) [CommRing K] :
    SmallUpper f K := by
  intro U hU
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hf)
  let V := Metric.ball (0 : M) r
  have hn : v ≠ 0 := by intro e; rw [e,map_zero] at hv; exact zero_ne_one hv
  have he := norm_pos_iff.mpr hn
  let c := (r/2)/‖v‖
  have hc : 0 < c := by unfold c; positivity
  have hi : c • v ∈ V := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact (div_mul_cancel₀ _ he.ne').trans_lt (half_lt_self hr)
  refine ⟨V,Metric.isOpen_ball,Metric.mem_ball_self hr,
    h.trans Set.inter_subset_left,(convex_ball _ _).contractibleSpace ⟨_,Metric.mem_ball_self hr⟩,
    f 0 + c,lt_add_of_pos_right _ hc,?_⟩
  intro t _ ht
  have eq : V ∩ {y | t < f y} = V ∩ {y | t - f 0 < L y} := by
    ext x
    exact and_congr_right (fun hx => show t < f x ↔ _ by
      rw [show f x = f 0 + L x from (h hx).2]; exact sub_lt_iff_lt_add'.symm)
  rw [eq]
  have hc' : Convex ℝ (V ∩ {y | t - f 0 < L y}) :=
    (convex_ball _ _).inter (convex_halfSpace_gt L.isLinear _)
  haveI := hc'.contractibleSpace ⟨_,hi,show t - f 0 < L (c • v) from by
    rw [map_smul,hv,smul_eq_mul,mul_one]; linarith⟩
  exact good_contractible _ _

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
