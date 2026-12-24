import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Submodules of arbitrary-rank projective modules over a PID -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Module
variable {R M ι : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M]

namespace Triangular
variable [LinearOrder ι] (f : M →ₗ[R] ι →₀ R)

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem last_coordinate {x : M} (h : f x ≠ 0) :
    ∃ i : ι, f x i ≠ 0 ∧ ∀ j > i, f x j = 0 := by
  have he := Finsupp.support_nonempty_iff.mpr h
  refine ⟨_,Finsupp.mem_support_iff.mp (Finset.max'_mem _ he),fun j hj => ?_⟩
  exact Finsupp.notMem_support_iff.mp fun e => (Finset.le_max' _ _ e).not_gt hj

omit [IsDomain R] in
/-- For each possible last coordinate, choose a vector whose coefficient
generates the ideal of leading coefficients at that index. -/
theorem generator (i : ι) :
    ∃ x : M, (∀ j > i, f x j = 0) ∧
      ∀ y : M, (∀ j > i, f y j = 0) → f x i ∣ f y i := by
  let I : Ideal R :=
    { carrier := {a | ∃ x : M, f x i = a ∧ ∀ j > i, f x j = 0}
      zero_mem' := ⟨0,by simp,by simp⟩
      add_mem' := by
        rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
        exact ⟨x+y,by simp,fun j hj => by simp [hx j hj,hy j hj]⟩
      smul_mem' := by
        rintro a _ ⟨x,rfl,hx⟩
        exact ⟨a • x,by simp,fun j hj => by simp [hx j hj]⟩ }
  obtain ⟨x,hx,h⟩ := Submodule.IsPrincipal.generator_mem I
  refine ⟨x,h,fun y hy => ?_⟩
  rw [hx,← Ideal.mem_span_singleton]
  rw [show Ideal.span {Submodule.IsPrincipal.generator I} = I from
    Submodule.IsPrincipal.span_singleton_generator I]
  exact ⟨y,rfl,hy⟩

omit [IsPrincipalIdealRing R] in
theorem independent (v : ι → M) (hv : ∀ i j, i < j → f (v i) j = 0) :
    LinearIndependent R (fun i : {i // f (v i) i ≠ 0} => v i.val) := by
  classical
  apply linearIndependent_iff.mpr
  intro l hl
  by_contra hn
  have hs := Finsupp.support_nonempty_iff.mpr hn
  let i := l.support.max' hs
  have hi : i ∈ l.support := Finset.max'_mem _ hs
  have H := congrArg ((Finsupp.lapply i.val).comp f) hl
  rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_zero] at H
  rw [Finset.sum_eq_single_of_mem i hi] at H
  · rw [map_smul] at H
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hi) i.property H
  intro j hj he
  have hji : j < i := lt_of_le_of_ne (Finset.le_max' _ _ hj) he
  rw [map_smul]
  change l j • f (v j.val) i.val = 0
  rw [hv _ _ hji,smul_zero]

theorem free [WellFoundedLT ι] (hf : Function.Injective f) : Free R M := by
  classical
  choose v hv hd using generator f
  let V : Submodule R M :=
    Submodule.span R (Set.range fun i : {i // f (v i) i ≠ 0} => v i.val)
  have aux (i : ι) : ∀ x : M, f x i ≠ 0 → (∀ j > i, f x j = 0) → x ∈ V := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro x hx h
      obtain ⟨a,ha⟩ := hd i x h
      have hne : f (v i) i ≠ 0 := left_ne_zero_of_mul (ha ▸ hx)
      have hm : v i ∈ V := Submodule.subset_span ⟨⟨i,hne⟩,rfl⟩
      have hr : x - a • v i ∈ V := by
        by_cases he : f (x - a • v i) = 0
        · rw [hf (he.trans (map_zero f).symm)]
          exact V.zero_mem
        obtain ⟨j,hj,hj'⟩ := last_coordinate f he
        refine ih j ?_ _ hj hj'
        by_contra! hji
        apply hj
        rcases hji.eq_or_lt with rfl | lt
        · simp [ha,mul_comm]
        · simp [h j lt,hv i j lt]
      exact (sub_add_cancel x (a • v i)) ▸ V.add_mem hr (V.smul_mem a hm)
  refine Free.of_basis (Basis.mk (independent f v hv) ?_)
  intro x _
  by_cases he : f x = 0
  · rw [hf (he.trans (map_zero f).symm)]
    exact V.zero_mem
  obtain ⟨i,hi,h⟩ := last_coordinate f he
  exact aux i x hi h

end Triangular

/-- A submodule of an integral projective module is free even in infinite
rank. Applied below to the boundary groups of the singular chains. -/
theorem submodule_free_projective [Projective R M] (S : Submodule R M) : Free R S := by
  obtain ⟨s,hs⟩ := projective_def.mp (inferInstance : Projective R M)
  obtain ⟨_,_⟩ := exists_wellFoundedLT M
  exact Triangular.free (s.comp S.subtype) (hs.injective.comp S.subtype_injective)

end
end ConjectureE.GeometricCohomology.Lefschetz
