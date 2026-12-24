import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Clearing a common denominator for coordinates over a domain -/

namespace ConjectureE.ConnectedSections
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Module Submodule
variable {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

variable [Module.Finite R M]

theorem scaled_mem {v : Fin (finrank R M) → M} (h : LinearIndependent R v) (x : M) :
    ∃ c : R, c ≠ 0 ∧ c • x ∈ span R (Set.range v) := by
  by_contra! no
  have H := h.finCons' x v (by
    intro c y hy he
    by_contra ne
    exact no c ne ((eq_neg_of_add_eq_zero_left he).symm ▸ neg_mem hy))
  have hh := H.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  exact Nat.not_succ_le_self _ hh

theorem common_scale {v : Fin (finrank R M) → M} (h : LinearIndependent R v) :
    ∃ d : R, d ≠ 0 ∧ ∀ x : M, d • x ∈ span R (Set.range v) := by
  obtain ⟨n,w,hw⟩ := Module.Finite.exists_fin (R := R) (M := M)
  choose c hn hc using fun i => scaled_mem h (w i)
  refine ⟨∏ i, c i,Finset.prod_ne_zero_iff.mpr (fun i _ => hn i),?_⟩
  intro x
  obtain ⟨a,rfl⟩ := (mem_span_range_iff_exists_fun R).mp
    (show x ∈ span R (Set.range w) by rw [hw]; trivial)
  rw [Finset.smul_sum]
  apply sum_mem
  intro i _
  obtain ⟨r,hr⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
  rw [smul_comm,hr,mul_comm,mul_smul]
  exact smul_mem _ _ (smul_mem _ _ (hc i))

/-- Multiplication by one nonzero scalar factors through a finite
free module. This argument also works for modules with torsion. -/
theorem dual_scale (R M : Type) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    ∃ (d : R) (n : ℕ) (v : Fin n → M) (l : Fin n → M →ₗ[R] R),
      d ≠ 0 ∧ ∀ x, ∑ i, l i x • v i = d • x := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank
    (le_refl (finrank R M))
  obtain ⟨d,hd,h⟩ := common_scale hv
  choose c hc using fun x => (mem_span_range_iff_exists_fun R).mp (h x)
  let f := Fintype.linearCombination R v
  have eq (x : M) : f (c x) = d • x := hc x
  have inj := hv.fintypeLinearCombination_injective
  let L : M →ₗ[R] (Fin (finrank R M) → R) := {
    toFun := c
    map_add' := fun x y => inj (show f (c (x+y)) = f (c x + c y) by
      rw [eq,map_add,eq,eq,smul_add])
    map_smul' := fun r x => inj (show f (c (r • x)) = f (r • c x) by
      rw [eq,map_smul,eq,smul_comm]) }
  exact ⟨d,_,v,fun i => (LinearMap.proj i).comp L,hd,hc⟩

end
end ConjectureE.ConnectedSections
