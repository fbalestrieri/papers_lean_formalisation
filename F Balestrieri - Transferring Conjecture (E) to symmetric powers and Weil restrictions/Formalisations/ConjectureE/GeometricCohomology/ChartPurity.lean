import ConjectureE.GeometricCohomology.PolynomialOpen
import ConjectureE.GeometricCohomology.LocalTrace
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! # Extending across a closed subset in an étale chart -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Purity
open SliceTest
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace Divisor
variable {k : Type} [Field k] [CharZero k]

open Family
open scoped Polynomial
attribute [local instance] Polynomial.algebra
variable {R A : Type} [CommRing R] [CommRing A]

/-- The trace is taken only over the complement of the image of the
closed subset. There the entire inverse image lies in the given open. -/
theorem projected [Algebra k R] [Algebra.Smooth k R] [IsDomain R] [IsNoetherianRing R]
    (j : S ⟶ space A) [IsOpenImmersion j] (I : Ideal A)
    (hj : ∀ y : PrimeSpectrum A, y ∉ Set.range j ↔ I ≤ y.asIdeal)
    (m : PrimeSpectrum A) [m.asIdeal.IsMaximal] (φ : R[X] →+* A)
    (hf : φ.Finite) (hfl : φ.Flat)
    (hp : ∀ M : Ideal A, M.IsPrime → I ≤ M →
      M.comap φ = m.asIdeal.comap φ → M = m.asIdeal)
    (hs : Function.Surjective ((Ideal.Quotient.mk m.asIdeal).comp φ))
    (he : ((algebraMap A (Localization.AtPrime m.asIdeal)).comp φ).FormallyEtale)
    (d : R) (hd : d ≠ 0) (hdI : φ (Polynomial.C d) ∈ I)
    (P : R[X]) (hP : P.Monic) (hPI : φ P ∈ I)
    (hn : 0 < n) (x : H S n 2) : LocalExtension j hn x m := by
  let f := spec φ
  haveI : IsIntegral (space R[X]) := (affine_isIntegral_iff _).mpr inferInstance
  haveI : IsFinite f := (IsFinite.SpecMap_iff _).mpr hf
  haveI : Flat f := (HasRingHomProperty.Spec_iff (P := @Flat)
    (φ := CommRingCat.ofHom φ)).mpr hfl
  haveI : LocallyOfFinitePresentation f := by
    letI := φ.toAlgebra
    haveI : Module.Finite R[X] A := hf
    haveI : Algebra.FinitePresentation R[X] A := Algebra.FinitePresentation.of_finiteType.mp
      inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)
      (φ := CommRingCat.ofHom φ)).mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let J := I.comap φ
  let U : (space R[X]).Opens := ⟨(PrimeSpectrum.zeroLocus (J : Set R[X]))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  let s := (f ⁻¹ᵁ U).ι
  have hu (y : PrimeSpectrum R[X]) (hy : y ∉ Set.range U.ι) :
      Polynomial.C d ∈ y.asIdeal ∧ P ∈ y.asIdeal := by
    rw [U.range_ι] at hy
    have h : J ≤ y.asIdeal := not_not.mp hy
    exact ⟨h hdI, h hPI⟩
  have hb : Set.range s ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    by_contra ht
    apply z.property
    exact Ideal.comap_mono ((hj _).mp ht)
  let b := IsOpenImmersion.lift j s hb
  have ht := polynomial_open (k := k) U.ι d hd P hP hu hn
    (tr (f ∣_ U) n 2 (rootsPullback b n 2 x)) (f m)
  have hm := point_mono φ m hs
  have hp' : ∀ y : space A, y ∉ Set.range j → f y = f m → y = m := by
    intro y hy he
    exact PrimeSpectrum.ext (hp y.asIdeal y.isPrime ((hj y).mp hy)
      (congrArg PrimeSpectrum.asIdeal he))
  obtain ⟨W, a, ha, hw, t, htm⟩ := etale_near φ hf m he
  rw [← htm] at hm ht hp' ⊢
  exact local_of_trace j f a t hp' (isPullback_morphismRestrict f U).flip b
    (IsOpenImmersion.lift_fac ..) hn x ht

/-- Local purity on a chart of relative dimension at least two. -/
theorem on_chart [IsAlgClosed k] [Algebra k A] [Algebra.FiniteType k A]
    {l : ℕ} (j : S ⟶ space A) [IsOpenImmersion j]
    (I : Ideal A) (hj : ∀ y : PrimeSpectrum A, y ∉ Set.range j ↔ I ≤ y.asIdeal)
    (m : PrimeSpectrum A) [m.asIdeal.IsMaximal] (v : Fin (l+1+1) → A)
    (hv : (MvPolynomial.aeval (R := k) v).toRingHom.Etale)
    (hd : ringKrullDim A ≤ ↑(l+1+1)) (hI : ringKrullDim (A ⧸ I) ≤ l)
    (hn : 0 < n) (x : H S n 2) : LocalExtension j hn x m := by
  obtain ⟨φ, d, P, hf, hfl, hp, hs, he, hd', hdI, hP, hPI⟩ :=
    GeometricCohomology.FiniteProjection.vertical (k := k) m.asIdeal I v hv hd hI
  haveI : Algebra.Smooth k (MvPolynomial (Fin (l+1)) k) := {}
  exact projected (k := k) j I hj m φ hf hfl hp hs he d hd' hdI P hP hPI hn x

end
end ConjectureE.SheafLift.Purity
