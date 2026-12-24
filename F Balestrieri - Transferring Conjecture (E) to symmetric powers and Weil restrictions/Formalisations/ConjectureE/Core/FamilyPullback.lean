import ConjectureE.Core.PushBaseChange
import ConjectureEGeometry.ChowRamifiedClosedBaseChange
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Fibres of a family as pullbacks of points of the affine line

The comparison uses scheme-theoretic fibres. In particular neither the
reducedness of a special fibre nor separability of its points is needed.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.FlatCurvePullback
open scoped Polynomial TensorProduct
noncomputable section

namespace ConjectureE
universe u

namespace ZeroCycle

variable (K A : Type u) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]

/-- Pulling a point back to a finite affine scheme gives its fundamental cycle. -/
theorem pull_specPoint :
    letI := finite_over_base (K := K) (A := A)
    letI := IsArtinianRing.of_finite K A
    pullCycles (toBase K A) (point (specPoint K)) = fundamental A := by
  classical
  letI := finite_over_base (K := K) (A := A)
  letI := IsArtinianRing.of_finite K A
  letI := Fintype.ofFinite (PrimeSpectrum A)
  let p := toBase K A
  let w := specPoint K
  letI := Fintype.ofFinite (Incidence.closedAbove p w)
  let c (x : PrimeSpectrum A) : ClosedPoint (Spec (.of A)) :=
    ⟨x, (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
      (IsArtinianRing.isMaximal_of_isPrime x.asIdeal)⟩
  let e : PrimeSpectrum A ≃ Incidence.closedAbove p w :=
    ⟨fun x => ⟨c x, Subtype.ext (Subsingleton.elim _ _)⟩, fun y => y.val.val,
      fun _ => rfl, fun _ => rfl⟩
  change FreeAbelianGroup.lift _ (FreeAbelianGroup.of w) = _
  rw [FreeAbelianGroup.lift_apply_of, ← e.sum_comp, fundamental]
  apply Finset.sum_congr rfl
  intro x _
  have field (v : Spec (.of K)) : IsField ((Spec (.of K)).presheaf.stalk v) := by
    rw [Subsingleton.elim v (IsLocalRing.closedPoint K)]
    exact (stalkClosedPointIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField K)
  have h : localFibreIdeal p x = ⊥ := by
    simp only [localFibreIdeal, IsLocalRing.isField_iff_maximalIdeal_eq.mp (field (p x)),
      Ideal.map_bot]
  let d := (localFibreIdeal p x).quotEquivOfEqBot h
  have length : fibreLength p x = (Module.length (Localization.AtPrime x.asIdeal)
      (Localization.AtPrime x.asIdeal)).toNat :=
    congrArg ENat.toNat (d.length_eq.trans
      (ringLength_congr ((StructureSheaf.stalkIso A x).symm.toRingEquiv.toCommRingCatIso)))
  exact congrArg (· • point (c x)) length

end ZeroCycle

namespace Family
open ZeroCycle

variable (K : Type u) [Field K]

abbrev line := Spec (.of K[X])
abbrev lineBase : line K ⟶ Spec (.of K) := toBase K K[X]

theorem line_ft : LocallyOfFiniteType (lineBase K) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

variable {K}

abbrev atMap (t : K) : Spec (.of K) ⟶ line K :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t))

theorem at_closed (t : K) : IsClosedImmersion (atMap t) :=
  IsClosedImmersion.spec_of_surjective _ (Polynomial.eval_surjective t)

attribute [local instance] at_closed

theorem at_base (t : K) : atMap t ≫ lineBase K = 𝟙 _ := by
  unfold atMap lineBase toBase
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  ext a
  exact Polynomial.eval_C

def atCycle (t : K) : ZeroCycle (line K) :=
  ZeroCycles.pushforward (atMap t) (point (specPoint K))

variable (K A : Type u) [Field K] [CommRing A] [Algebra K[X] A]
abbrev parameter : Spec (.of A) ⟶ line K := Spec.map (CommRingCat.ofHom (algebraMap K[X] A))

theorem parameter_finite [Module.Finite K[X] A] : IsFinite (parameter K A) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

theorem parameter_flat [Module.Free K[X] A] : Flat (parameter K A) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

theorem fiber_cartesian (t : K) :
    letI := (Polynomial.evalRingHom t).toAlgebra
    IsPullback (toBase K (K ⊗[K[X]] A))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[K[X]] K ⊗[K[X]] A).toRingHom))
      (atMap t) (parameter K A) := by
  letI := (Polynomial.evalRingHom t).toAlgebra
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K[X] K A)

attribute [local instance] line_ft parameter_finite

variable {K A} {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [Module.Finite K[X] A] (g : Spec (.of A) ⟶ X) (hg : g ≫ p = base K A)

omit [LocallyOfFiniteType p] in
theorem map_ft (h : g ≫ p = base K A) : LocallyOfFiniteType g := by
  haveI : LocallyOfFiniteType (g ≫ p) := by
    rw [h]
    exact inferInstanceAs (LocallyOfFiniteType (parameter K A ≫ lineBase K))
  exact locallyOfFiniteType_of_comp g p

/-- All multiplicities are taken before applying the map to X. -/
theorem fiber_eq_push_pull (t : K) :
    letI := LocallyOfFiniteType.jacobsonSpace p
    letI := map_ft p g hg
    fiber p g hg t = push g (pullCycles (parameter K A) (atCycle t)) := by
  letI := (Polynomial.evalRingHom t).toAlgebra
  let B := K ⊗[K[X]] A
  let i := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : A →ₐ[K[X]] B).toRingHom)
  have pb : IsPullback (toBase K B) i (atMap t) (parameter K A) := fiber_cartesian K A t
  letI : IsClosedImmersion i := MorphismProperty.of_isPullback pb inferInstance
  letI : IsFinite (toBase K B) := finite_over_base
  letI := map_ft p g hg
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := LocallyOfFiniteType.jacobsonSpace (parameter K A ≫ lineBase K)
  letI := IsArtinianRing.of_finite K B
  change push (i ≫ g) (fundamental B) = _
  rw [atCycle, pull_closed_push _ _ _ _ pb, pull_specPoint, push_comp,
    push_eq_pushforward i]

end Family
end ConjectureE
