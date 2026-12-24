import ConjectureE.ComparisonTheory.DivisorOpen
import ConjectureE.ComparisonTheory.FiniteChart

/-! # Shrinking the base so the missing points form a finite étale divisor -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.ComparisonTheory.Curves
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}}
    {A R C : Type} [CommRing A] [CommRing R] [CommRing C] {k : Type} [Field k]
open TopologicalSpace
open Polynomial
open scoped nonZeroDivisors

theorem shrink_points [IsDomain R] [CharZero R] [IsNoetherianRing R]
    [IsAffine X] [IsReduced X] (g : X ⟶ space R)
    {r : R} (hr : r ≠ 0)
    (hf : IsFinite (pullback.snd g (spec (algebraMap R (Localization.Away r))))) :
    ∃ (T : Scheme.{0}) (_ : IsAffine T) (_ : Nonempty T) (i : T ⟶ space R),
      IsOpenImmersion i ∧ IsFinite (pullback.snd g i) ∧ Etale (pullback.snd g i) := by
  let E := Localization.Away r
  haveI : IsDomain E := IsLocalization.isDomain_of_le_nonZeroDivisors E
    (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  haveI : CharZero E := charZero_of_injective_ringHom
    (IsLocalization.injective E (powers_le_nonZeroDivisors_of_noZeroDivisors hr))
  haveI : IsNoetherianRing E := IsLocalization.isNoetherianRing
    (Submonoid.powers r) E inferInstance
  let i := spec (algebraMap R E)
  let a := pullback.snd g i
  haveI : IsFinite a := hf
  haveI := isAffine_of_isAffineHom a
  haveI := isReduced_of_isOpenImmersion (pullback.fst g i)
  obtain ⟨s,hs,he⟩ := shrink_reduced a
  let D := Localization.Away s
  haveI : IsDomain D := IsLocalization.isDomain_of_le_nonZeroDivisors D
    (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  let j := spec (algebraMap E D)
  haveI : Etale (pullback.snd a j) := he
  have h := (IsPullback.of_hasPullback a j).paste_horiz (IsPullback.of_hasPullback g i)
  refine ⟨space D,inferInstance,⟨⟨⊥,inferInstance⟩⟩,j ≫ i,inferInstance,?_⟩
  rw [← h.isoPullback_inv_snd]
  exact ⟨inferInstance,inferInstance⟩

theorem missing_points [IsDomain R] [CharZero R] [IsNoetherianRing R]
    {P : R[X]} (hp : P ≠ 0) :
    ∃ (Z : Scheme.{0}) (z : Z ⟶ space R[X]) (_ : IsClosedImmersion z),
      Set.range (spec (algebraMap R[X] (Localization.Away P))) = (Set.range z)ᶜ ∧
        ∃ (T : Scheme.{0}) (_ : IsAffine T) (_ : Nonempty T) (i : T ⟶ space R),
          IsOpenImmersion i ∧ IsFinite (pullback.snd (z ≫ spec (algebraMap R R[X])) i) ∧
            Etale (pullback.snd (z ≫ spec (algebraMap R R[X])) i) := by
  let I := (Ideal.span {P}).radical
  let D := R[X] ⧸ I
  let z := spec (Ideal.Quotient.mk I)
  haveI : IsClosedImmersion z := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective
  haveI : _root_.IsReduced D := (Ideal.isRadical_iff_quotient_reduced I).mp
    (Ideal.radical_isRadical _)
  haveI : IsReduced (space D) := (affine_isReduced_iff _).mpr inferInstance
  refine ⟨space D,z,inferInstance,?_,?_⟩
  · change Set.range (PrimeSpectrum.comap (algebraMap R[X] (Localization.Away P))) =
      (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)))ᶜ
    rw [PrimeSpectrum.localization_away_comap_range _ P,PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
    simp only [I,PrimeSpectrum.zeroLocus_radical,PrimeSpectrum.zeroLocus_span]
  · haveI : Algebra.IsAlgebraic R D := polynomial_quotient I hp
      (Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨r,hr,hf⟩ := shrink_finite (R := R) (A := D)
    have h : z ≫ spec (algebraMap R R[X]) = spec (algebraMap R D) := by
      change spec (algebraMap R[X] D) ≫ _ = _
      rw [spec_comp,← IsScalarTower.algebraMap_eq]
    rw [h]
    exact shrink_points _ hr hf

end
end ConjectureE.ComparisonTheory.Curves
