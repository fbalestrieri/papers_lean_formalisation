import ConjectureE.GeometricCohomology.Restriction.UniformTrace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-! # Generic factorization of scalar multiplication through a free module -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

variable {S M : Type} [CommRing S] [AddCommGroup M] [Module S M]

theorem span_up_to_scalar [IsDomain S] [Module.Finite S M] (N : Submodule S M)
    (h : ∀ x : M, ∃ r : S, r ≠ 0 ∧ r • x ∈ N) :
    ∃ r : S, r ≠ 0 ∧ ∀ x : M, r • x ∈ N := by
  classical
  have aux (s : Finset M) : ∃ r : S, r ≠ 0 ∧ ∀ x ∈ s, r • x ∈ N := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_ne_zero,by simp⟩
    | @insert x s _ ih =>
      obtain ⟨a,ha,hx⟩ := h x
      obtain ⟨b,hb,hs⟩ := ih
      refine ⟨a*b,mul_ne_zero ha hb,?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [mul_comm,mul_smul]
        exact N.smul_mem b hx
      rw [mul_smul]
      exact N.smul_mem a (hs y hy)
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := S) (M := M)
  obtain ⟨r,hr,h'⟩ := aux s
  refine ⟨r,hr,fun x => ?_⟩
  have hx : x ∈ Submodule.span S (s : Set M) := hs.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact h' x hx
  | zero => rw [smul_zero]; exact N.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact N.smul_mem a hx

theorem maximal_span [IsDomain S] [Module.Finite S M]
    {v : Fin (Module.finrank S M) → M} (h : LinearIndependent S v) (x : M) :
    ∃ r : S, r ≠ 0 ∧ r • x ∈ Submodule.span S (Set.range v) := by
  by_contra! h'
  have H := h.finCons' x v (by
    intro c y hy he
    by_contra hc
    exact h' _ hc ((eq_neg_of_add_eq_zero_left he).symm ▸
      (Submodule.span S (Set.range v)).neg_mem hy))
  have hl := H.fintype_card_le_finrank
  rw [Fintype.card_fin] at hl
  exact Nat.not_succ_le_self _ hl

theorem generic_factor [IsDomain S] [Module.Finite S M] :
    ∃ r : S, r ≠ 0 ∧ FactorsFree S M r := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (le_refl (Module.finrank S M))
  let N := Submodule.span S (Set.range v)
  obtain ⟨r,hr,h⟩ := span_up_to_scalar N (maximal_span hv)
  let e : M →ₗ[S] N := (r • LinearMap.id).codRestrict N h
  let b := Module.Basis.span hv
  refine ⟨r,hr,_,fun i => (b.coord i).comp e,fun i => N.subtype (b i),fun x => ?_⟩
  have hs := congrArg N.subtype (b.sum_repr (e x))
  rw [map_sum] at hs
  refine Eq.trans hs.symm (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul,LinearMap.comp_apply,Module.Basis.coord_apply]

end
end ConjectureE.GeometricCohomology.Lefschetz
