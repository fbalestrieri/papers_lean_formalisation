import ConjectureEGeometry.BrauerFunctor
import ConjectureEGeometry.BrauerQuotient
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Finiteness of the Brauer quotient over the ground field

Apply the finiteness hypothesis to the identity field extension and transport
the quotient by constants along the canonical isomorphism with the original
scheme.
-/
open CategoryTheory AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
open ZeroCycles
noncomputable section
universe u v
variable {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))

/-- Finiteness after every finite extension implies finiteness over k. -/
theorem finite_modulo_self (fin : FiniteOverExtensions p) : Finite (ModuloConstants p) := by
  let i := extensionProjection k p
  haveI : IsIso (fieldExtensionMap (K := k) k) := by
    change IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
    exact inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
  haveI : IsIso i := inferInstanceAs (IsIso (CategoryTheory.Limits.pullback.fst p (fieldExtensionMap k)))
  let j := inv i
  have h : j ≫ extensionStructure k p = p := by
    have fid : fieldExtensionMap (K := k) k = 𝟙 _ := Spec.map_id _
    have hi : i ≫ p = extensionStructure k p := by
      change CategoryTheory.Limits.pullback.fst _ _ ≫ _ = _
      exact CategoryTheory.Limits.pullback.condition.trans ((congrArg (extensionStructure k p ≫ ·) fid).trans (Category.comp_id _))
    rw [← hi, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  haveI := fin k
  have surj : Function.Surjective (brauerPullback j) := by
    intro b
    refine ⟨brauerPullback i b, ?_⟩
    change (brauerPullback j).comp (brauerPullback i) b = _
    rw [← brauerPullback_comp, IsIso.inv_hom_id, brauerPullback_id]
    rfl
  rw [← h]
  exact finite_modulo_of_surjective _ j surj (fun b => brauerPullback_constant _ j ⟨b, rfl⟩)

end
end ConjectureEGeometry.EtaleBrauer
