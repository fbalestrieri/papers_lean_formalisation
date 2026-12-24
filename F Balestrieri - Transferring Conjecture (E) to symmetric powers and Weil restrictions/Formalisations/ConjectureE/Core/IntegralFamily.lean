import ConjectureE.Core.FamilyNorm
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Integral schemes finite and surjective over the affine line

A finite surjection from an integral scheme gives a finite torsion-free
module over K[T], hence a free one. This lets us use the family relation
without fixing any particular affine coordinates on the source.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.FlatCurvePullback
open scoped Polynomial
noncomputable section

namespace ConjectureE
universe u

namespace ZeroCycle

theorem push_congr {X Y : Scheme.{u}} [JacobsonSpace Y] {f g : X ⟶ Y}
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] (h : f = g) : push f = push g := by
  subst g
  rfl

theorem push_iso_pull {X Y S : Scheme.{u}} [JacobsonSpace Y]
    (e : X ⟶ Y) [IsIso e] (f : Y ⟶ S) [IsFinite f] (g : X ⟶ S) [IsFinite g]
    (h : e ≫ f = g) (z : ZeroCycle S) :
    push e (pullCycles g z) = pullCycles f z := by
  have pb : IsPullback g e (𝟙 S) f := IsPullback.of_vert_isIso ⟨by rw [h, Category.comp_id]⟩
  rw [push_eq_pushforward, ← pull_closed_push _ _ _ _ pb, ZeroCycles.pushforward_id]
  rfl

end ZeroCycle

namespace Family
open ZeroCycle
attribute [local instance] line_ft parameter_finite parameter_flat

variable {K : Type u} [Field K] {Z X : Scheme.{u}}

/-- Already one point above the generic point detects injectivity. -/
theorem parameter_injective (A : Type u) [CommRing A] [Algebra K[X] A]
    [Surjective (parameter K A)] : Function.Injective (algebraMap K[X] A) := by
  obtain ⟨x, hx⟩ := Surjective.surj (f := parameter K A) (⊥ : PrimeSpectrum K[X])
  have e : Ideal.comap (algebraMap K[X] A) x.asIdeal = ⊥ :=
    congrArg PrimeSpectrum.asIdeal hx
  exact (RingHom.injective_iff_ker_eq_bot _).mpr
    (le_bot_iff.mp ((Ideal.ker_le_comap _).trans e.le))

variable (f : Z ⟶ line K) [IsFinite f] [IsIntegral Z] [Surjective f]

theorem presentation :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K[X] A)
      (_ : Module.Finite K[X] A) (_ : Module.Free K[X] A)
      (e : Spec (.of A) ≅ Z), e.hom ≫ f = parameter K A := by
  letI : IsAffine Z := isAffine_of_isAffineHom f
  let A := Γ(Z, ⊤)
  let e := Z.isoSpec.symm
  let φ := Spec.preimage (e.hom ≫ f)
  letI : Algebra K[X] A := φ.hom.toAlgebra
  have h : e.hom ≫ f = parameter K A := (Spec.map_preimage _).symm
  haveI : IsFinite (parameter K A) := h ▸ inferInstanceAs (IsFinite (e.hom ≫ f))
  haveI : Surjective (parameter K A) := h ▸ inferInstanceAs (Surjective (e.hom ≫ f))
  haveI : Module.Finite K[X] A := (IsFinite.SpecMap_iff φ).mp inferInstance
  haveI : Module.IsTorsionFree K[X] A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (parameter_injective A)
  exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.free_of_finite_type_torsion_free', e, h⟩

theorem flat_of_integral : Flat f := by
  obtain ⟨A, _, _, _, _, _, e, he⟩ := presentation f
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Flat) e.hom, he]
  exact parameter_flat K A

theorem integral_fiber_eq (p : X ⟶ Spec (.of K)) [IsProper p] (g : Z ⟶ X)
    [LocallyOfFiniteType g] (hg : g ≫ p = f ≫ lineBase K) :
    letI := LocallyOfFiniteType.jacobsonSpace p
    CH0.mk p (push g (pullCycles f (atCycle 0))) =
      CH0.mk p (push g (pullCycles f (atCycle 1))) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := LocallyOfFiniteType.jacobsonSpace (f ≫ lineBase K)
  obtain ⟨A, _, _, _, _, _, e, he⟩ := presentation f
  have h : (e.hom ≫ g) ≫ p = base K A := by
    rw [Category.assoc, hg, ← Category.assoc, he]
    rfl
  have rel := CH0.mk_fiber_eq p (e.hom ≫ g) h
  rw [fiber_eq_push_pull, fiber_eq_push_pull, push_comp, push_comp,
    push_iso_pull _ _ _ he, push_iso_pull _ _ _ he] at rel
  exact rel

end Family
end ConjectureE
