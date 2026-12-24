import ConjectureE.GeometricCohomology.Restriction.HessianTest

/-! # Positive real planes for a positive Levi form -/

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

open Support
variable {P Q R : Set X}

open Module
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    (Q : M →L[ℝ] M →L[ℝ] ℝ) (J : M →ₗ[ℝ] M)

def polarRestriction (T : Submodule ℝ M) : M →ₗ[ℝ] Module.Dual ℝ T where
  toFun := fun v =>
    { toFun := fun t => Q v t.val + Q t.val v
      map_add' := by
        intro a b
        simp only [Submodule.coe_add,map_add,ContinuousLinearMap.add_apply]
        abel
      map_smul' := by
        intro c a
        simp [mul_add] }
  map_add' := by
    intro a b
    ext t
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_add,LinearMap.add_apply,
      ContinuousLinearMap.add_apply]
    abel
  map_smul' := by
    intro c a
    ext t
    simp [mul_add]

theorem positive_normal (h : ∀ v, v ≠ 0 → 0 < Q v v + Q (J v) (J v))
    (T : Submodule ℝ M) (ht : finrank ℝ T + finrank ℝ T < finrank ℝ M) :
    ∃ v, 0 < Q v v ∧ ∀ t ∈ T, Q v t + Q t v = 0 := by
  let L := polarRestriction Q T
  let d := L.prod (L.comp J)
  have he : ¬ Function.Injective d := by
    intro hd
    have H := LinearMap.finrank_le_finrank_of_injective hd
    rw [finrank_prod,Subspace.dual_finrank_eq] at H
    exact ht.not_ge H
  obtain ⟨v,hv,hn⟩ := SetLike.exists_of_lt
    (bot_lt_iff_ne_bot.mpr (mt LinearMap.ker_eq_bot.mp he))
  have hz : v ≠ 0 := hn
  have he' : (L v,L (J v)) = (0,0) := hv
  obtain ⟨a,b⟩ := Prod.mk.inj he'
  by_cases hv' : 0 < Q v v
  · exact ⟨v,hv',fun t ht => DFunLike.congr_fun a ⟨t,ht⟩⟩
  exact ⟨J v,by linarith [h v hz],fun t ht => DFunLike.congr_fun b ⟨t,ht⟩⟩

theorem positive_space (h : ∀ v, v ≠ 0 → 0 < Q v v + Q (J v) (J v))
    (n : ℕ) (hn : 2 * n ≤ finrank ℝ M) :
    ∃ T : Submodule ℝ M, n ≤ finrank ℝ T ∧ ∀ t ∈ T, t ≠ 0 → 0 < Q t t := by
  induction n with
  | zero => exact ⟨⊥,Nat.zero_le _,fun t ht h => (h ht).elim⟩
  | succ n ih =>
    obtain ⟨T,ht,hT⟩ := ih (by omega)
    by_cases hlt : n + 1 ≤ finrank ℝ T
    · exact ⟨T,hlt,hT⟩
    obtain ⟨v,hv,ho⟩ := positive_normal Q J h T (by omega)
    have h' : T < T ⊔ Submodule.span ℝ {v} := by
      refine lt_of_le_not_ge le_sup_left (fun H => ?_)
      have he : Submodule.span ℝ {v} ≤ T := le_sup_right.trans H
      have ht' := he (Submodule.subset_span (Set.mem_singleton v))
      linarith [ho v ht']
    refine ⟨_,Nat.succ_le_of_lt (ht.trans_lt (Submodule.finrank_lt_finrank_of_lt h')),?_⟩
    intro x hx hx'
    obtain ⟨t,ht,u,hu,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    by_cases hc : c = 0
    · rw [hc,zero_smul,add_zero] at hx' ⊢
      exact hT t ht hx'
    have hq : 0 ≤ Q t t := by
      by_cases he : t = 0
      · simp [he]
      exact (hT t ht he).le
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    linarith [mul_pos (sq_pos_of_ne_zero hc) hv,congrArg (c * ·) (ho t ht)]

theorem positive_axes (h : ∀ v, v ≠ 0 → 0 < Q v v + Q (J v) (J v))
    (hn : 6 ≤ finrank ℝ M) :
    ∃ (N : Submodule ℝ M) (e : (Three × N) ≃L[ℝ] M),
       ∀ v, v ≠ 0 → 0 < Q (e (v,0)) (e (v,0)) := by
  obtain ⟨T,ht,hT⟩ := positive_space Q J h 3 hn
  obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp (show finrank ℝ Three ≤ finrank ℝ T by
    simpa [Three,Sphere.E] using ht)
  let L := T.subtype.comp i
  have hL : Function.Injective L := Subtype.val_injective.comp hi
  obtain ⟨N,hN⟩ := L.range.exists_isCompl
  let e := ((LinearEquiv.ofInjective L hL).prodCongr (LinearEquiv.refl ℝ N)).trans
    (L.range.prodEquivOfIsCompl N hN)
  refine ⟨N,e.toContinuousLinearEquiv,fun v hv => ?_⟩
  have he : e.toContinuousLinearEquiv (v,0) = L v := by
    change L v + (0 : M) = _
    rw [add_zero]
  rw [he]
  exact hT _ (i v).property (fun h => hv (hL (h.trans (map_zero L).symm)))

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
