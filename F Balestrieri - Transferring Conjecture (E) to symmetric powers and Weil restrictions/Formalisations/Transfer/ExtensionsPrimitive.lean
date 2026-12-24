import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Minpoly.Finite

/-! # A primitive element for a product of finite extensions

The embeddings are indexed by the disjoint union of those of each factor.
Avoiding finitely many proper linear subspaces separates all their values,
even when some of the factors coincide.
-/

open Polynomial
namespace ConjectureE.Transfer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

private theorem separating_element {K A L ι : Type} [Field K] [Infinite K] [CommRing A]
    [Algebra K A] [Field L] [Algebra K L] [Finite ι] (f : ι → A →ₐ[K] L)
    (hf : Function.Injective f) : ∃ x : A, Function.Injective fun i => f i x := by
  let J := {p : ι × ι // p.1 ≠ p.2}
  let U (p : J) := LinearMap.ker ((f p.val.1).toLinearMap - (f p.val.2).toLinearMap)
  have h (p : J) : U p ≠ ⊤ := by
    intro he
    apply p.property
    apply hf
    ext x
    have hx : x ∈ U p := he.symm ▸ Submodule.mem_top
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U h
  exact ⟨x,fun i j he => by
    by_contra hn
    exact hx ⟨(i,j),hn⟩ (LinearMap.mem_ker.mpr (sub_eq_zero.mpr he))⟩

theorem primitive_product (K : Type) [Field K] [CharZero K] [Infinite K] {ι : Type} [Fintype ι] [Nonempty ι]
    (E : ι → Type) [∀ i, Field (E i)] [∀ i, Algebra K (E i)] [∀ i, Module.Finite K (E i)] :
    ∃ x : ∀ i, E i, (minpoly K x).natDegree = Module.finrank K (∀ i, E i) ∧
      (minpoly K x).Separable := by
  classical
  let L := AlgebraicClosure K
  let J := Σ i, E i →ₐ[K] L
  let f (z : J) := z.2.comp (Pi.evalAlgHom K E z.1)
  have hf : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have eq (a : ∀ i, E i) : u (a i) = v (a j) := DFunLike.congr_fun h a
    by_cases he : j = i
    · subst j
      have e : u = v := by
        ext t
        simpa using eq (Pi.single i t)
      subst v
      rfl
    · have h' := eq (Pi.single i (1 : E i))
      simp [he] at h'
  obtain ⟨x,hx⟩ := separating_element f hf
  let g : J → (minpoly K x).rootSet L := fun i =>
    ⟨f i x,mem_rootSet.mpr ⟨minpoly.ne_zero_of_finite K x,
      by rw [aeval_algHom_apply,minpoly.aeval,map_zero]⟩⟩
  have hg : Function.Injective g := fun _ _ he => hx (congrArg Subtype.val he)
  have h₁ := Fintype.card_le_of_injective g hg
  rw [show Fintype.card J = Module.finrank K (∀ i, E i) by
    rw [Module.finrank_pi_fintype]
    exact Fintype.card_sigma.trans (Finset.sum_congr rfl fun i _ => AlgHom.card K (E i) L)] at h₁
  have h₂ := ncard_rootSet_le (minpoly K x) L
  rw [← Set.fintypeCard_eq_ncard] at h₂
  have h₃ := minpoly.natDegree_le (A := K) x
  exact ⟨x,le_antisymm h₃ (h₁.trans h₂),
    (card_rootSet_eq_natDegree_iff_of_splits (minpoly.ne_zero_of_finite K x)
      (IsAlgClosed.splits (k := L) _)).mp (le_antisymm h₂ (h₃.trans h₁))⟩

end
end ConjectureE.Transfer
