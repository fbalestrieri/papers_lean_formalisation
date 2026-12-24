import ConjectureE.BrauerGeometry.VeroneseChange

/-! # Invariant coordinates for a semilinear Galois action -/

open Module MvPolynomial
namespace ConjectureE.Gabber.Param.Veronese
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] {m d n : ℕ}
    {ι : Type} {G : Fin (d+1) → MvPolynomial (Fin (m+1)) L}

variable {V : Type} [AddCommGroup V] [Module L V]

/-- A genuine semilinear action. No scalar factor is allowed in the
composition law. -/
structure Semilinear (T : Gal(L/F) → V → V) : Prop where
  id : ∀ x, T 1 x = x
  comp : ∀ σ τ x, T (σ * τ) x = T σ (T τ x)
  add : ∀ σ x y, T σ (x+y) = T σ x + T σ y
  smul : ∀ σ (a : L) (x : V), T σ (a • x) = σ a • T σ x

namespace Semilinear
variable {T : Gal(L/F) → V → V} (h : Semilinear T)
include h

theorem sum (σ : Gal(L/F)) [Fintype ι] (f : ι → V) :
    T σ (∑ i, f i) = ∑ i, T σ (f i) :=
  map_sum (AddMonoidHom.mk' (T σ) (h.add σ)) _ _

variable [FiniteDimensional F L]

theorem trace_fixed (x : V) (σ : Gal(L/F)) :
    T σ (∑ τ, T τ x) = ∑ τ, T τ x := by
  rw [h.sum]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => (h.comp σ τ x).symm)

/-- Artin independence makes the invariant vectors span V over L. -/
theorem span_fixed : Submodule.span L {x | ∀ σ, T σ x = x} = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f,hf,hs⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  apply hf
  ext x
  let d (σ : Gal(L/F)) := f (T σ x)
  have he : ∑ σ : Gal(L/F), d σ • σ.toAlgHom.toLinearMap = 0 := by
    ext a
    have H := hs (Submodule.subset_span (show ∀ σ, T σ (∑ τ, T τ (a • x)) = _
      from h.trace_fixed (a • x)))
    rw [LinearMap.mem_ker,map_sum] at H
    simp only [h.smul,map_smul,smul_eq_mul] at H
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,
      AlgEquiv.coe_algHom,LinearMap.zero_apply,smul_eq_mul,d]
    simpa only [mul_comm] using H
  have hind := (linearIndependent_algHom_toLinearMap F L L).comp _
    (AlgEquiv.coe_algHom_injective (R := F) (A₁ := L) (A₂ := L))
  have hz := linearIndependent_iff'.mp hind _ d he 1 (Finset.mem_univ _)
  simpa only [d,h.id,LinearMap.zero_apply] using hz

theorem fixed_basis (e : Basis ι L V) : ∃ b : Basis ι L V, ∀ i σ, T σ (b i) = b i := by
  classical
  let b := Basis.ofSpan h.span_fixed.ge
  refine ⟨b.reindex (b.indexEquiv e),fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset h.span_fixed.ge (Set.mem_range_self _)

end Semilinear

end
end ConjectureE.Gabber.Param.Veronese
