import ConjectureE.DivisionTheory.DivisionClosureAction

/-! # The orbit polynomial and its integral derivative -/

namespace ConjectureE.DivisionTheory.Division
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open scoped nonZeroDivisors TensorProduct
open IsLocalRing
variable {k K L : Type} [Field k] [Field K] [Field L]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

open Polynomial

def rootsPoly (s : Finset S) := ∏ x ∈ s, (X - C x)

theorem rootsPoly_eval (s : Finset S) (x : S) :
    (rootsPoly s).eval x = ∏ a ∈ s, (x-a) := by
  rw [rootsPoly,eval_prod]
  simp only [eval_sub,eval_X,eval_C]

theorem rootsPoly_zero {s : Finset S} {x : S} (h : x ∈ s) :
    (rootsPoly s).eval x = 0 := by
  rw [rootsPoly_eval]
  exact Finset.prod_eq_zero h (sub_self x)

theorem rootsPoly_unit {q : Ideal S} [q.IsPrime] {s : Finset S} {x : S} (h : x ∈ s)
    (ht : ∀ a ∈ s, a ≠ x → x-a ∉ q) : (rootsPoly s).derivative.eval x ∉ q := by
  classical
  rw [rootsPoly,← Finset.mul_prod_erase _ _ h,derivative_mul,derivative_sub,
    derivative_X,derivative_C,sub_zero,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,
    sub_self,zero_mul,add_zero,eval_prod]
  intro e
  obtain ⟨a,ha,h'⟩ := Ideal.IsPrime.prod_mem_iff.mp e
  rw [eval_sub,eval_X,eval_C] at h'
  exact ht a (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1 h'

theorem rootsPoly_fixed {s : Finset S} (σ : S ≃+* S)
    (h : ∀ x ∈ s, σ x ∈ s) (i : ℕ) :
    σ ((rootsPoly s).coeff i) = (rootsPoly s).coeff i := by
  have he : (rootsPoly s).map σ.toRingHom = rootsPoly s := by
    rw [rootsPoly,Polynomial.map_prod]
    classical
    have e : s.image σ = s := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr h) (Finset.card_image_of_injective s σ.injective).ge
    simp only [Polynomial.map_sub,map_X,map_C]
    change (∏ x ∈ s, (X - C (σ x))) = _
    rw [← Finset.prod_image (f := fun x => X - C x) (g := σ) σ.injective.injOn,e]
  change σ.toRingHom _ = _
  rw [← coeff_map,he]

theorem moves_coefficient {q : Ideal S} [q.IsPrime] {s : Finset S} {x : S}
    (h : x ∈ s) (σ : S ≃+* S) (ht : ∀ a ∈ s, σ x - a ∉ q) :
    ∃ i, σ ((rootsPoly s).coeff i) - (rootsPoly s).coeff i ∉ q := by
  by_contra! hne
  let f := Ideal.Quotient.mk q
  have he : (rootsPoly s).map (f.comp σ.toRingHom) = (rootsPoly s).map f := by
    ext n
    rw [coeff_map,coeff_map,RingHom.comp_apply,← sub_eq_zero,← _root_.map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hne n)
  have he' := congrArg (Polynomial.eval (f (σ x))) he
  rw [eval_map,eval_map] at he'
  have H := eval₂_at_apply (p := rootsPoly s) (f.comp σ.toRingHom) x
  rw [rootsPoly_zero h,_root_.map_zero] at H
  have e : f ((rootsPoly s).eval (σ x)) = 0 := by
    rw [← eval₂_at_apply,← he']
    exact H
  rw [rootsPoly_eval] at e
  obtain ⟨a,ha,ha'⟩ := Ideal.IsPrime.prod_mem_iff.mp (Ideal.Quotient.eq_zero_iff_mem.mp e)
  exact ht a ha ha'

variable [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L]
local notation "S₀" => integralClosure R L

def closureOrbit (H : Subgroup (Gal(L/K))) (x : S₀) : Finset S₀ :=
  (Set.finite_range (fun σ : H => actClosure R σ.val x)).toFinset

theorem mem_closureOrbit {H : Subgroup (Gal(L/K))} {x y : S₀} :
    y ∈ closureOrbit H x ↔ ∃ σ ∈ H, actClosure R σ x = y := by
  rw [closureOrbit,Set.Finite.mem_toFinset,Set.mem_range]
  exact ⟨fun ⟨σ,h⟩ => ⟨σ,σ.property,h⟩,fun ⟨σ,h,e⟩ => ⟨⟨σ,h⟩,e⟩⟩

theorem self_mem_closureOrbit (H : Subgroup (Gal(L/K))) (x : S₀) : x ∈ closureOrbit H x :=
  mem_closureOrbit.mpr ⟨1,H.one_mem,rfl⟩

theorem closureOrbit_map {H : Subgroup (Gal(L/K))} (x : S₀)
    {σ : Gal(L/K)} (hσ : σ ∈ H) (y : S₀) (hy : y ∈ closureOrbit H x) :
    actClosure R σ y ∈ closureOrbit H x := by
  obtain ⟨τ,hτ,rfl⟩ := mem_closureOrbit.mp hy
  exact mem_closureOrbit.mpr ⟨σ*τ,H.mul_mem hσ hτ,rfl⟩

theorem closureOrbit_fixed {H : Subgroup (Gal(L/K))} (x : S₀)
    {σ : Gal(L/K)} (hσ : σ ∈ H) (i : ℕ) :
    actClosure R σ ((rootsPoly (closureOrbit H x)).coeff i) =
      (rootsPoly (closureOrbit H x)).coeff i :=
  rootsPoly_fixed (s := closureOrbit H x) (actClosure R σ).toRingEquiv
    (fun y hy => closureOrbit_map x hσ y hy) i

end
end ConjectureE.DivisionTheory.Division
