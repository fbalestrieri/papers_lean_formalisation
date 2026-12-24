import ConjectureE.EtaleFibre.ClosedHilbert

/-! # Specializing a finite group action to a number field -/

open Filter Topology
open scoped nonZeroDivisors
namespace ConjectureE.EtaleFibre
open Hilbert LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {A B : Type} [CommRing A] [CommRing B]

theorem number_field_image [Algebra ℚ B] [Algebra.FiniteType ℚ B] (x : B →+* Closure) :
    ∃ (E : IntermediateField ℚ Closure) (_ : NumberField E) (y : B →+* E),
      Function.Surjective y ∧ ∀ b, E.val (y b) = x b := by
  let z := x.toRatAlgHom
  have h : z.range.IsAlgebraic := fun b _ => Algebra.IsAlgebraic.isAlgebraic b
  let E := h.toIntermediateField
  let y : B →ₐ[ℚ] E := z.rangeRestrict
  have sur : Function.Surjective y := z.rangeRestrict_surjective
  haveI : Algebra.FiniteType ℚ E := Algebra.FiniteType.of_surjective y sur
  haveI : Module.Finite ℚ E := Algebra.IsIntegral.finite
  exact ⟨E,NumberField.of_module_finite ℚ E,y.toRingHom,sur,fun _ => rfl⟩

theorem conjugate_action {E : IntermediateField ℚ Closure} (x : B →+* E)
    (sur : Function.Surjective x) (g : B →+* B)
    (σ : Absolute) (h : ∀ b, σ (E.val (x b)) = E.val (x (g b))) :
    ∃ τ : Gal(E/ℚ), ∀ b, τ (x b) = x (g b) := by
  let f : E →ₐ[ℚ] E := (σ.toAlgHom.comp E.val).codRestrict E.toSubalgebra (by
    intro t
    obtain ⟨b,rfl⟩ := sur t
    change σ (E.val (x b)) ∈ E
    rw [h]
    exact (x (g b)).property)
  exact ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f),
    fun b => E.val.injective (h b)⟩

/-- The selected specialization is surjective, so the resulting
automorphisms of its residue field are unique. -/
theorem invariant_specialization [IsDomain A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    [IsDomain B] (j : A →+* B) (inj : Function.Injective j) (fin : j.Finite) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (x : B →+* E),
      Function.Surjective x ∧ ∀ g : B →+* B, g.comp j = j →
        ∃ σ : Gal(E/ℚ), ∀ b, σ (x b) = x (g b) := by
  letI : Algebra A B := j.toAlgebra
  letI : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ A)
  haveI : IsScalarTower ℚ A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite A B := fin
  haveI : Algebra.FiniteType ℚ B := Algebra.FiniteType.trans (R := ℚ) (S := A) (A := B) inferInstance inferInstance
  obtain ⟨z,_,hz⟩ := transitive_specialization j inj fin one_ne_zero
  obtain ⟨E,hE,x,sur,he⟩ := number_field_image z
  refine ⟨E,inferInstance,hE,x,sur,fun g hg => ?_⟩
  obtain ⟨σ,hσ⟩ := hz (z.comp g) (by rw [RingHom.comp_assoc,hg])
  exact conjugate_action x sur g σ (by intro b; rw [he,he]; exact hσ b)

end
end ConjectureE.EtaleFibre
