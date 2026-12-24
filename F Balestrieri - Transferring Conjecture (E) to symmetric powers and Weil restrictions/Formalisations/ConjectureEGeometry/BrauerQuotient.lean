import ConjectureEGeometry.BrauerPullback
import ConjectureEGeometry.ZeroCycles

/-! # Brauer groups modulo constants

The quotient is taken by the image of the Brauer group of the ground field.
`FiniteOverExtensions` requires finiteness of this quotient after every finite
extension. A surjective pullback preserving constants passes finiteness to the
target quotient.
-/
open CategoryTheory AlgebraicGeometry
open ConjectureEGeometry.ZeroCycles
namespace ConjectureEGeometry.EtaleBrauer
universe u
noncomputable section
variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private instance constantsNormal (p : X ⟶ Spec (.of k)) :
    (constantBrauerSubgroup (.of k) p).Normal :=
  ⟨fun n hn g => by rwa [add_comm g n, add_assoc, add_neg_cancel, add_zero]⟩

abbrev ModuloConstants (p : X ⟶ Spec (.of k)) := Brauer X ⧸ constantBrauerSubgroup (.of k) p

def modConstants (p : X ⟶ Spec (.of k)) : Brauer X →+ ModuloConstants p := QuotientAddGroup.mk' _

def FiniteOverExtensions (p : X ⟶ Spec (.of k)) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L], Finite (ModuloConstants (extensionStructure L p))

theorem finite_modulo_of_surjective (p : Y ⟶ Spec (.of k)) (g : X ⟶ Y)
    (surj : Function.Surjective (brauerPullback g))
    (constant : ∀ a, brauerPullback g (brauerPullback p a) ∈ constantBrauerSubgroup (.of k) (g ≫ p))
    [Finite (ModuloConstants p)] : Finite (ModuloConstants (g ≫ p)) := by
  have maps : constantBrauerSubgroup (.of k) p ≤
      (constantBrauerSubgroup (.of k) (g ≫ p)).comap (brauerPullback g) := by
    rintro _ ⟨a, rfl⟩
    exact constant a
  let f := QuotientAddGroup.map _ _ _ maps
  apply Finite.of_surjective f
  intro c
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (constantBrauerSubgroup (.of k) (g ≫ p)) c
  obtain ⟨a, rfl⟩ := surj b
  exact ⟨modConstants p a, rfl⟩

end
end ConjectureEGeometry.EtaleBrauer
