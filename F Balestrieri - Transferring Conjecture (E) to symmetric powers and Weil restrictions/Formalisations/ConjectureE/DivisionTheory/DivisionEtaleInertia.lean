import ConjectureE.DivisionTheory.DivisionEtaleOrbit
import ConjectureE.DivisionTheory.DivisionEtaleSeparation

/-! # Inertia detects separation in the fixed ring -/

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

variable [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L]
local notation "S₀" => integralClosure R L

omit [FiniteDimensional K L] in
def fixedSubgroup (R : Type) [CommRing R] [Algebra R K] [Algebra R L] [IsScalarTower R K L]
    (H : Subgroup (Gal(L/K))) : AddSubgroup (integralClosure R L) where
  carrier := {x | ∀ σ ∈ H, actClosure R σ x = x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hx hy σ hσ => by rw [map_add,hx σ hσ,hy σ hσ]
  neg_mem' := fun hx σ hσ => by rw [map_neg,hx σ hσ]

omit [FiniteDimensional K L] in
def Inertia (H : Subgroup (Gal(L/K))) (q : Ideal S₀) : Prop :=
  ∀ σ : Gal(L/K), (∀ x : S₀, actClosure R σ x - x ∈ q) → σ ∈ H

theorem inertia_avoids (H : Subgroup (Gal(L/K))) (q : Ideal S₀) [q.IsPrime]
    [CharZero (S₀ ⧸ q)] (h : Inertia H q) (σ : Gal(L/K)) (hσ : σ ∉ H) :
    ∃ z : fixedSubgroup R H, actClosure R σ z.val - z.val ∉ q := by
  let f (τ : H) := (Ideal.Quotient.mk q).toAddMonoidHom.comp
    ((actClosure R σ).toAddMonoidHom - (actClosure R τ.val).toAddMonoidHom)
  have he (τ : H) (x : S₀) : f τ x ≠ 0 ↔ actClosure R σ x - actClosure R τ.val x ∉ q :=
    not_congr Ideal.Quotient.eq_zero_iff_mem
  have hn (τ : H) : ∃ x, f τ x ≠ 0 := by
    by_contra! hne
    have Hσ : σ * τ.val⁻¹ ∈ H := by
      apply h
      intro x
      obtain ⟨y,rfl⟩ := (actClosure R τ.val).surjective x
      have hy : actClosure R σ y - actClosure R τ.val y ∈ q :=
        Ideal.Quotient.eq_zero_iff_mem.mp (hne y)
      have e : actClosure R (σ * τ.val⁻¹) (actClosure R τ.val y) = actClosure R σ y := by
        change actClosure R (σ * τ.val⁻¹ * τ.val) y = _
        rw [inv_mul_cancel_right]
      rwa [e]
    exact hσ (by simpa using H.mul_mem Hσ τ.property)
  letI := Fintype.ofFinite H
  obtain ⟨x,hx⟩ := avoid_pair Finset.univ f 0 (fun τ _ => hn τ)
  have hm : ∀ a ∈ closureOrbit H x, actClosure R σ x - a ∉ q := by
    intro a ha
    obtain ⟨τ,hτ,rfl⟩ := mem_closureOrbit.mp ha
    exact (he ⟨τ,hτ⟩ x).mp (hx _ (Finset.mem_univ _)).1
  obtain ⟨i,hi⟩ := moves_coefficient (self_mem_closureOrbit H x) (actClosure R σ).toRingEquiv hm
  exact ⟨⟨_,fun _ hτ => closureOrbit_fixed x hτ i⟩,hi⟩

theorem avoid_subgroup {S : Type} [CommRing S] [IsDomain S] [CharZero S]
    {M : Type} [AddCommGroup M] {G : Type} [Finite G]
    (A : AddSubgroup M) (f : G → M →+ S) (b : M) (hb : b ∈ A)
    (h : ∀ i, ∃ x ∈ A, f i x ≠ 0) :
    ∃ z ∈ A, ∀ i, f i z ≠ 0 ∧ f i (z+b) ≠ 0 := by
  letI := Fintype.ofFinite G
  have H (i : G) : ∃ x, (f i).comp A.subtype x ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := h i
    exact ⟨⟨x,hx⟩,hx'⟩
  obtain ⟨z,hz⟩ := avoid_pair Finset.univ (fun i => (f i).comp A.subtype) ⟨b,hb⟩
    (fun i _ => H i)
  exact ⟨z.val,z.property,fun i => hz i (Finset.mem_univ _)⟩

theorem separate_fixed (H : Subgroup (Gal(L/K))) (q : Ideal S₀) [q.IsPrime]
    [CharZero (S₀ ⧸ q)] (h : Inertia H q) (b : S₀) (hb : b ∈ fixedSubgroup R H) :
    ∃ z ∈ fixedSubgroup R H, ∀ σ ∉ H, actClosure R σ z - z ∉ q ∧
        actClosure R σ (z+b) - (z+b) ∉ q := by
  let G := {σ : Gal(L/K) // σ ∉ H}
  let f (σ : G) := (Ideal.Quotient.mk q).toAddMonoidHom.comp
    ((actClosure R σ.val).toAddMonoidHom - AddMonoidHom.id S₀)
  have he (σ : G) (x : S₀) : f σ x ≠ 0 ↔ actClosure R σ.val x - x ∉ q :=
    not_congr Ideal.Quotient.eq_zero_iff_mem
  have hn (σ : G) : ∃ x ∈ fixedSubgroup R H, f σ x ≠ 0 := by
    obtain ⟨x,hx⟩ := inertia_avoids H q h σ.val σ.property
    exact ⟨x,x.property,(he σ x.val).mpr hx⟩
  obtain ⟨z,hz,hz'⟩ := avoid_subgroup (fixedSubgroup R H) f b hb hn
  refine ⟨z,hz,fun σ hσ => ?_⟩
  have hh := hz' ⟨σ,hσ⟩
  exact ⟨(he ⟨σ,hσ⟩ z).mp hh.1,(he ⟨σ,hσ⟩ (z + b)).mp hh.2⟩

end
end ConjectureE.DivisionTheory.Division
