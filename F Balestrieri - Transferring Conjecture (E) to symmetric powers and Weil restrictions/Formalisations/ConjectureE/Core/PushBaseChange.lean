import ConjectureE.Core.Descent
import ConjectureEGeometry.LocalBaseChange

/-!
# Scalar extension and proper pushforward

Over a characteristic-zero field the tensor product of a residue field
with an extension is finite étale over that extension. Its Artinian local
factors therefore all have length one. This identifies localisation defined
using lengths with the sum over the maximal quotients in the scheme library.
-/

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
noncomputable section

namespace ConjectureE
open ConjectureEGeometry

universe u

namespace ZeroCycle

variable {K L D : Type u} [Field K] [Field L] [Field D] {X Y : Scheme.{u}}

theorem push_eq_pushforward (f : X ⟶ Y) [IsProper f] [JacobsonSpace Y] :
    push f = ZeroCycles.pushforward f := rfl

theorem degree_eq_degree (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] :
    degree p = ZeroCycles.degree p := rfl

theorem length_at_reduced_point (A : Type u) [CommRing A] [IsArtinianRing A]
    [_root_.IsReduced A] (x : PrimeSpectrum A) :
    let R := Localization.AtPrime x.asIdeal
    (Module.length R R).toNat = 1 := by
  let R := Localization.AtPrime x.asIdeal
  letI : Field R := Ring.KrullDimLE.isField_of_isReduced.toField
  exact congrArg ENat.toNat (Module.length_eq_one R R)

variable (L) [Algebra K L] [CharZero K] (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]

theorem extendedPoint_eq_fibreCycle [Algebra K D] [Module.Finite K D]
    (i : Spec (.of D) ⟶ X) [IsClosedImmersion i] (hi : i ≫ p = toBase K D) :
    extendedPoint L p i hi = ZeroCycles.Localization.fibreCycle L p i hi := by
  classical
  let A := L ⊗[K] D
  letI : IsArtinianRing A := IsArtinianRing.of_finite L A
  letI : Algebra.Etale L A := ZeroCycles.Localization.tensor_etale K L D
  letI : _root_.IsReduced A := Algebra.FormallyUnramified.isReduced_of_field L A
  letI := Fintype.ofFinite (PrimeSpectrum A)
  letI := LocallyOfFiniteType.jacobsonSpace (ZeroCycles.extensionStructure L p)
  let b := ZeroCycles.LocalizationFibre.tensorImmersion L p i hi
  change push b (fundamental A) = _
  rw [push_eq_pushforward, fundamental, map_sum, ZeroCycles.Localization.fibreCycle,
    ← (IsArtinianRing.primeSpectrumEquivMaximalSpectrum (R := A)).sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  rw [length_at_reduced_point A x, one_smul]
  change ZeroCycles.pushforward b (ZeroCycles.point _) = _
  rw [ZeroCycles.pushforward_point, ZeroCycles.Localization.multiplicity_closedImmersion,
    one_smul]
  apply congrArg ZeroCycles.point
  apply Subtype.ext
  exact (ZeroCycles.LocalizationFibre.factorImmersion_apply L p i hi
    (IsArtinianRing.primeSpectrumEquivMaximalSpectrum x).asIdeal _).symm

theorem baseChange_eq_localize :
    baseChange L p = ZeroCycles.Localization.localize L p := by
  apply FreeAbelianGroup.lift_ext
  intro x
  letI : Algebra K (X.residueField x.val) := (residueMap p x.val).toAlgebra
  letI : Module.Finite K (X.residueField x.val) := residueMap_finite p x
  letI := isClosed_singleton_iff_isClosedImmersion.mp x.property
  rw [baseChange, FreeAbelianGroup.lift_apply_of]
  erw [ZeroCycles.Localization.localize_point]
  exact extendedPoint_eq_fibreCycle (D := X.residueField x.val) L p
    (X.fromSpecResidueField x.val) (residue_over_base p x)

/-- This applies also to infinite extensions, in particular completions. -/
theorem baseChange_push (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType q]
    (f : X ⟶ Y) [IsProper f] (hf : f ≫ q = p) (z : ZeroCycle X) :
    letI := LocallyOfFiniteType.jacobsonSpace q
    letI := LocallyOfFiniteType.jacobsonSpace (structureMap L q)
    letI := extendMap_ft L p q f hf
    baseChange L q (push f z) = push (extendMap L p q f hf) (baseChange L p z) := by
  subst p
  rw [baseChange_eq_localize, baseChange_eq_localize]
  exact (ZeroCycles.LocalBaseChange.pushforward_localize L f q z).symm

end ZeroCycle

end ConjectureE
