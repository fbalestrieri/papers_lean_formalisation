import ConjectureE.GeometricCohomology.Restriction.Functionals
import ConjectureE.GeometricCohomology.Restriction.Orientation

/-! # Primitives with prescribed evaluations at point classes -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [Field K] [Field L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

variable {A B D : Set X}

abbrev PointCycle (X : TopCat.{0}) (K : Type) [Field K] :=
  ∀ x : X, closedForms ({x} : Set X) K 4

def Oriented (z : PointCycle X K) : Prop :=
  ∀ U, Chart U → ∃ e : Hc U K 4 ≃ₗ[K] K,
    ∀ x, ∀ hx : x ∈ U, e (along hx (hc (z x))) = 1

variable {l : SC X K 3 →ₗ[K] K} {z : PointCycle X K}
    {w v : SC X K 4 →ₗ[K] K} {g : X → K}

def atPoint {x : X} (hx : x ∈ A) (z : PointCycle X K) : closedForms A K 4 :=
  Submodule.inclusion (closedForms_mono (Set.singleton_subset_iff.mpr hx)) (z x)

theorem Oriented.compatible (h : Oriented z) {w : Set X → SC X K 4 →ₗ[K] K}
    (hw : ∀ A, Chart A → Primitive l A (w A)) :
    Compatible (fun U x => w U (z x).val) := by
  intro U V hu hv i
  obtain ⟨e,he⟩ := h U hu
  obtain ⟨f,hf⟩ := (hw U hu).diff ((hw V hv).mono i)
  refine ⟨f (e.symm 1),fun x hx => ?_⟩
  have hc' : e.symm 1 = hc (atPoint hx z) := e.symm_apply_eq.mpr (he x hx).symm
  rw [hc',hf,add_comm]
  exact (sub_add_cancel _ _).symm

theorem Oriented.agree (h : Oriented z) (hu : Chart A) (hw : Primitive l A w)
    (hv : Primitive l A v) (he : ∀ x ∈ A, w (z x).val = v (z x).val) : Agrees A w v := by
  obtain ⟨e,ht⟩ := h A hu
  obtain ⟨f,hf⟩ := hw.diff hv
  obtain ⟨u,hu⟩ := hu.nonempty
  have he' : f (hc (atPoint hu z)) = 0 := (hf _).trans (sub_eq_zero.mpr (he u hu))
  intro x hd hx
  let t : closedForms A K 4 := ⟨x,hd,hx⟩
  have hr : hc t = e (hc t) • hc (atPoint hu z) := by
    apply e.injective
    rw [map_smul,show e (hc (atPoint hu z)) = 1 from ht u hu,smul_eq_mul,mul_one]
  apply sub_eq_zero.mp
  exact (hf t).symm.trans (by rw [hr,map_smul,he',smul_zero])

theorem Oriented.adjust (h : Oriented z) (hu : Chart A) (hw : Primitive l A w)
    (c : K) (he : ∀ x ∈ A, w (z x).val = g x + c) :
    ∃ t, Primitive l A t ∧ ∀ x ∈ A, t (z x).val = g x := by
  obtain ⟨e,ht⟩ := h A hu
  obtain ⟨f,hf⟩ := (e.toLinearMap.comp (exactForms A K 4).mkQ).exists_extend
  have h' (x : closedForms A K 4) : f x.val = e (hc x) := DFunLike.congr_fun hf x
  refine ⟨w - c • f,?_,?_⟩
  · intro x hx
    let y : closedForms A K 4 := ⟨deriv x,Node.Cohomology.d_d x _ _,
      (supp_deriv x).trans hx⟩
    have hy : f (deriv x) = 0 := (h' y).trans
      (by rw [(hc_zero y).mpr ⟨x,hx,rfl⟩,map_zero])
    rw [LinearMap.sub_apply,LinearMap.smul_apply,hy,smul_zero,sub_zero,hw _ hx]
  intro x hx
  have hy : f (z x).val = 1 := (h' (atPoint hx z)).trans (ht x hx)
  rw [LinearMap.sub_apply,LinearMap.smul_apply,hy,smul_eq_mul,mul_one,he x hx,add_sub_cancel_right]

variable [CompactSpace X] [T2Space X]

theorem Oriented.local (a : Atlas X) [Subsingleton (integral X 1)] (h : Oriented z)
    (l : SC X K 3 →ₗ[K] K) (hl : ∀ x : SC X K 2, l (deriv x) = 0) :
    ∃ g : X → K, ∀ U, Chart U → ∃ t, Primitive l U t ∧ ∀ x ∈ U, t (z x).val = g x := by
  have he (U : Set X) : ∃ t, Chart U → Primitive l U t := by
    by_cases h : Chart U
    · obtain ⟨t,ht⟩ := primitive_of_zero l hl (h.low K)
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun h' => False.elim (h h')⟩
  choose w hw using he
  obtain ⟨g,hg⟩ := Compatible.global a (h.compatible hw)
  refine ⟨g,fun U hU => ?_⟩
  obtain ⟨c,hc⟩ := hg U hU
  exact h.adjust hU (hw U hU) c hc

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
