import ConjectureE.GeometricCohomology.DeRham.Partial

/-! # Extension into interpolating terms -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
namespace Local

variable {X Y Z : TopCat.{0}} {x y : X}

variable {A C : Term X} {B D : Term Y} {f : Y ⟶ X}

namespace Valid

variable {K : Submodule ℝ (A × B)}

theorem scaled {a u : A} {c : ℝ} (hc : c ≠ 0) :
    u + c • a ∈ A.van x ↔ At x ((-c)⁻¹ • u) a := by
  rw [At]
  nth_rw 2 [← Submodule.smul_mem_iff (A.van x) (neg_ne_zero.mpr hc)]
  rw [smul_sub,
    smul_inv_smul₀ (neg_ne_zero.mpr hc),neg_smul,sub_neg_eq_add]

theorem adjoin (h : Valid f K) (hi : Interpolates B) (a : A) :
    ∃ b : B, Valid f (K ⊔ Submodule.span ℝ {(a,b)}) := by
  obtain ⟨b,hb⟩ := h.interpolate hi a
  refine ⟨b,?_⟩
  intro y p hp
  obtain ⟨q,hq,r,hr,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hr
  by_cases hc : c = 0
  · rw [hc,zero_smul,add_zero]
    exact h y _ hq
  intro he
  exact (scaled hc).mpr (hb y _ (K.smul_mem ((-c)⁻¹) hq) ((scaled hc).mp he)).symm

theorem total (h : Maximal (Valid f) K) (hi : Interpolates B) (a : A) :
    ∃ b : B, (a,b) ∈ K := by
  obtain ⟨b,hb⟩ := h.1.adjoin hi a
  refine ⟨b,h.2 hb le_sup_left ?_⟩
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

theorem linear (h : Maximal (Valid f) K) (hi : Interpolates B) :
    ∃ L : A →ₗ[ℝ] B, ∀ a, (a,L a) ∈ K := by
  let p := (LinearMap.fst ℝ A B).comp K.subtype
  have hp : Function.Surjective p := by
    intro a
    obtain ⟨b,hb⟩ := total h hi a
    exact ⟨⟨(a,b),hb⟩,rfl⟩
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨(LinearMap.snd ℝ A B).comp (K.subtype.comp s),fun a => ?_⟩
  have he : (s a).val.1 = a := DFunLike.congr_fun hs a
  change (a,(s a).val.2) ∈ K
  have hsa : (a,(s a).val.2) = (s a).val := Prod.ext he.symm rfl
  rw [hsa]
  exact (s a).property

theorem extend (h : Valid f K) (hi : Interpolates B) :
    ∃ L : A →ₗ[ℝ] B, Over f L ∧ ∀ p ∈ K, ∀ y, At y (L p.1) p.2 := by
  obtain ⟨J,hj,H⟩ := h.maximal
  obtain ⟨L,hL⟩ := linear H hi
  exact ⟨L,fun y a ha => H.1 y _ (hL a) ha,
    fun p hp y => H.1.unique (hL _) (hj hp) (At.refl _ _)⟩

end Valid

theorem Interpolates.factor (hi : Interpolates B)
    {V : Type} [AddCommGroup V] [Module ℝ V]
    (i : V →ₗ[ℝ] A) (g : V →ₗ[ℝ] B) (h : ∀ y u, i u ∈ A.van (f y) → g u ∈ B.van y) :
    ∃ L : A →ₗ[ℝ] B, Over f L ∧ ∀ u y, At y (L (i u)) (g u) := by
  have hv : Valid f (LinearMap.range (i.prod g)) := by
    rintro y _ ⟨u,rfl⟩
    exact h y u
  obtain ⟨L,hL,e⟩ := hv.extend hi
  exact ⟨L,hL,fun u y => e _ ⟨u,rfl⟩ y⟩

end Local
end DeRham

end
end ConjectureE.GeometricCohomology
