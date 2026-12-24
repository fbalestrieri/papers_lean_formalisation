import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A finite family of generators and its dual functionals -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

open scoped TensorProduct
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {d r m n : ℕ}

theorem dual_frame (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Projective R M] :
    ∃ (m : ℕ) (v : Fin m → M) (a : Fin m → Dual R M), ∀ z, ∑ i, a i z • v i = z := by
  obtain ⟨m,f,g,_,_,e⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine ⟨m,fun i => f (Pi.basisFun R _ i),fun i => (LinearMap.proj i).comp g,?_⟩
  intro z
  have H := congrArg f ((Pi.basisFun R _).sum_repr (g z))
  simp only [map_sum,map_smul,Pi.basisFun_repr] at H
  exact H.trans (LinearMap.congr_fun e z)

variable [Fintype ι] [Algebra R K]

theorem dual_frame_apply (v : ι → M) (a : ι → Dual R M) (h : ∀ z, ∑ i, a i z • v i = z)
    (u : Dual K (K ⊗[R] M)) (z : M) :
    u (1 ⊗ₜ[R] z) = ∑ i, u (1 ⊗ₜ[R] v i) * algebraMap R K (a i z) := by
  calc
    _ = u (1 ⊗ₜ[R] (∑ i, a i z • v i)) := by rw [h]
    _ = _ := by
      rw [TensorProduct.tmul_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one,mul_comm,
        ← smul_eq_mul,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem dual_frame_rank [Module.Finite R M] (v : ι → M) (a : ι → Dual R M)
    (h : ∀ z, ∑ i, a i z • v i = z) :
    finrank K (K ⊗[R] M) ≤
      finrank K (Submodule.span K (Set.range fun j => fun i => algebraMap R K (a j (v i)))) := by
  let V := K ⊗[R] M
  let r := fun j i => algebraMap R K (a j (v i))
  let H := Submodule.span K (Set.range r)
  let ev : Dual K V →ₗ[K] (ι → K) :=
    LinearMap.pi fun i => LinearMap.applyₗ ((1 : K) ⊗ₜ[R] v i)
  have he (u : Dual K V) : ev u ∈ H := by
    have e : ev u = ∑ j, u (1 ⊗ₜ[R] v j) • r j := by
      funext i
      rw [Finset.sum_apply]
      exact dual_frame_apply v a h u _
    rw [e]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j)))
  have hi : Function.Injective (ev.codRestrict H he) := by
    intro u w hw
    have e (i : ι) : u (1 ⊗ₜ[R] v i) = w (1 ⊗ₜ[R] v i) :=
      congrFun (congrArg Subtype.val hw) i
    apply (TensorProduct.isBaseChange R M K).algHom_ext
    intro z
    change u (1 ⊗ₜ[R] z) = w (1 ⊗ₜ[R] z)
    rw [dual_frame_apply v a h u,dual_frame_apply v a h w]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * algebraMap R K (a i z)) (e i)
  have e : finrank K (Dual K V) = finrank K V := by
    rw [finrank_eq_card_basis (finBasis K V).dualBasis,Fintype.card_fin]
  exact e.symm.le.trans (LinearMap.finrank_le_finrank_of_injective hi)

end
end ConjectureE.Gabber
