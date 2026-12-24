import ConjectureE.Core.FamilyPullback
import ConjectureEGeometry.ChowFiniteFlatLocalization

/-!
# Restriction of scalars for a family

For a finite extension L/K the same total scheme over L[T] is finite free
over K[T]. Pulling a K-rational parameter back to L gives precisely the
corresponding L-rational point, once. This shows that the norm descends
to the Chow group and identifies its image with the range of transfer.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.FlatCurvePullback
open scoped Polynomial TensorProduct
noncomputable section

namespace ConjectureE
universe u

namespace ZeroCycle

theorem fundamental_field (K : Type u) [Field K] :
    fundamental K = point (specPoint K) := by
  have h := degree_fundamental K K
  rw [toBase_self, Module.finrank_self, Nat.cast_one] at h
  rw [eq_spec (fundamental K), h, one_smul]

theorem pull_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} [IsFinite f] [IsFinite g]
    (h : f = g) : pullCycles f = pullCycles g := by
  subst g
  rfl

theorem pull_comp {X Y Z : Scheme.{u}} (g : Z ⟶ Y) [IsFinite g] [Flat g]
    (f : Y ⟶ X) [IsFinite f] (z : ZeroCycle X) :
    pullCycles (g ≫ f) z = pullCycles g (pullCycles f z) := by
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro x
  change FreeAbelianGroup.coeff x (pullCycles _ _) = FreeAbelianGroup.coeff x (pullCycles _ _)
  rw [coeff_pullCycles, coeff_pullCycles, coeff_pullCycles, fibreLength_comp,
    Nat.cast_mul, mul_assoc]
  rfl

end ZeroCycle

namespace Family
open ZeroCycle
attribute [local instance] Polynomial.algebra at_closed parameter_finite parameter_flat line_ft

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

theorem polynomial_free : Module.Free K[X] L[X] :=
  Module.Free.of_equiv (Algebra.IsPushout.equiv K K[X] L L[X]).toLinearEquiv

theorem polynomial_finite [Module.Finite K L] : Module.Finite K[X] L[X] := by
  let e := (Algebra.IsPushout.equiv K K[X] L L[X]).toLinearEquiv
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem line_cartesian : IsPullback (lineBase L) (parameter K L[X]) (toBase K L)
    (lineBase K) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout K L K[X] L[X])

theorem at_cartesian (t : K) :
    IsPullback (atMap (algebraMap K L t)) (toBase K L) (parameter K L[X]) (atMap t) := by
  refine IsPullback.of_right ?_ ?_ (line_cartesian K L)
  · rw [at_base, at_base]
    exact IsPullback.id_horiz _
  · unfold atMap parameter toBase
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => Polynomial.eval_map_apply (p := a) (algebraMap K L) t

attribute [local instance] polynomial_finite polynomial_free

theorem pull_atCycle [Module.Finite K L] (t : K) :
    pullCycles (parameter K L[X]) (atCycle t) = atCycle (algebraMap K L t) := by
  letI : IsFinite (toBase K L) := finite_over_base
  rw [atCycle, pull_closed_push _ _ _ _ (at_cartesian K L t).flip, pull_specPoint,
    fundamental_field]
  rfl

variable (A : Type u) [CommRing A] [Algebra L[X] A] [Algebra K[X] A]
    [IsScalarTower K[X] L[X] A]

theorem parameter_comp : parameter L A ≫ parameter K L[X] = parameter K A := by
  unfold parameter
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (IsScalarTower.algebraMap_eq K[X] L[X] A).symm

theorem base_comp : base L A ≫ toBase K L = base K A := by
  change (parameter L A ≫ lineBase L) ≫ toBase K L = parameter K A ≫ lineBase K
  rw [Category.assoc, (line_cartesian K L).w, ← Category.assoc, parameter_comp K L A]

variable {K A} [Module.Finite K L] [Module.Finite L[X] A] [Module.Free L[X] A]
    [Module.Finite K[X] A] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [IsProper p]
    (g : Spec (.of A) ⟶ extended L p) (hg : g ≫ structureMap L p = base L A)

theorem norm_fiber (h : (g ≫ projection L p) ≫ p = base K A) (t : K) :
    norm L p (fiber (structureMap L p) g hg (algebraMap K L t)) =
      fiber p (g ≫ projection L p) h t := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := LocallyOfFiniteType.jacobsonSpace (structureMap L p)
  letI := projection_finite L p
  letI := map_ft _ g hg
  have he : pullCycles (parameter K A) (atCycle t) =
      pullCycles (parameter L A) (atCycle (algebraMap K L t)) := by
    rw [← pull_congr (parameter_comp K L A), pull_comp, pull_atCycle]
  rw [fiber_eq_push_pull, fiber_eq_push_pull, push_comp, he]
  rfl

end Family

namespace CH0
open ZeroCycle

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [IsProper p]

/-- Transfer descends for every finite field extension, including inseparable ones. -/
theorem normDescends (L : Type u) [Field L] [Algebra K L] [Module.Finite K L] :
    NormDescends p L := by
  apply (transfer_iff p L).mpr
  intro A _ _ _ _ _ g hg
  letI := Polynomial.algebra K L
  letI : Algebra K[X] A := Algebra.compHom A (algebraMap K[X] L[X])
  letI : IsScalarTower K[X] L[X] A := IsScalarTower.of_algebraMap_eq' rfl
  letI := Family.polynomial_finite K L
  letI := Family.polynomial_free K L
  letI := Module.Finite.trans (R := K[X]) L[X] A
  letI := Module.Free.trans (R := K[X]) (S := L[X]) (M := A)
  have h : (g ≫ projection L p) ≫ p = Family.base K A := by
    rw [Category.assoc, projection, pullback.condition, ← Category.assoc]
    change (g ≫ structureMap L p) ≫ _ = _
    rw [hg, Family.base_comp K L A]
  have h₀ := Family.norm_fiber L p g hg h 0
  have h₁ := Family.norm_fiber L p g hg h 1
  rw [map_zero] at h₀
  rw [map_one] at h₁
  rw [h₀, h₁]
  exact mk_fiber_eq p (g ≫ projection L p) h

/-- The norm subgroup in the modified group is exactly the image on classes. -/
theorem norms_eq_transfer_range (L : Type u) [Field L] [Algebra K L] [Module.Finite K L] :
    norms L p = (transfer p L (normDescends p L)).range := by
  ext a
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨mk _ z, rfl⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨z, rfl⟩ := mk_surjective _ b
    exact ⟨z, rfl⟩

end CH0

end ConjectureE
