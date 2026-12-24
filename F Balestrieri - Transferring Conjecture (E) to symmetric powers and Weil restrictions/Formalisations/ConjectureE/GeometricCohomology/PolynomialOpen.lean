import ConjectureE.GeometricCohomology.VerticalProjection
import ConjectureE.GeometricCohomology.LineLocal
import ConjectureE.SpreadCover.CompletionLocus

/-! # Local extension on an open in a polynomial chart -/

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

/-- Closed points at which the coordinates generate the residue field
induce monomorphisms to the target of the projection. -/
theorem point_mono (φ : R →+* A) (m : PrimeSpectrum A) [m.asIdeal.IsMaximal]
    (h : Function.Surjective ((Ideal.Quotient.mk m.asIdeal).comp φ)) :
    Mono ((space A).fromSpecResidueField m ≫ spec φ) := by
  let f := (algebraMap A m.asIdeal.ResidueField).comp φ
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a, rfl⟩ := m.asIdeal.algebraMap_residueField_surjective x
    obtain ⟨b, hb⟩ := h (Ideal.Quotient.mk m.asIdeal a)
    refine ⟨b, ?_⟩
    rw [show f = _ from rfl, RingHom.comp_apply, ← sub_eq_zero, ← map_sub,
      Ideal.algebraMap_residueField_eq_zero]
    exact Ideal.Quotient.eq.mp hb
  haveI : IsClosedImmersion (spec f) := IsClosedImmersion.spec_of_surjective _ hf
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
    Category.assoc, ← Spec.map_comp]
  exact inferInstanceAs (Mono (Spec.map (Scheme.Spec.residueFieldIso (.of A) m).inv ≫ spec f))

theorem etale_near [IsNoetherianRing R] (φ : R →+* A) (hf : φ.Finite)
    (m : PrimeSpectrum A)
    (he : ((algebraMap A (Localization.AtPrime m.asIdeal)).comp φ).FormallyEtale) :
    m ∈ SpreadCover.locus (spec φ) := by
  apply SpreadCover.locus_spec (CommRingCat.ofHom φ) hf
  letI := φ.toAlgebra
  change Algebra.IsEtaleAt R m.asIdeal
  apply RingHom.formallyEtale_algebraMap.mp
  rw [IsScalarTower.algebraMap_eq R A (Localization.AtPrime m.asIdeal)]
  exact he

/-- Extension on affine space off the simultaneous vanishing of one
horizontal equation and one monic equation in the last variable. -/
theorem polynomial_open [Algebra k R] [Algebra.Smooth k R] [IsDomain R]
    (j : S ⟶ space R[X]) [IsOpenImmersion j]
    (d : R) (hd : d ≠ 0) (P : R[X]) (hP : P.Monic)
    (h : ∀ y : PrimeSpectrum R[X], y ∉ Set.range j →
      Polynomial.C d ∈ y.asIdeal ∧ P ∈ y.asIdeal)
    (hn : 0 < n) (x : H S n 2) (t : PrimeSpectrum R[X]) :
    LocalExtension j hn x t := by
  let p := spec (algebraMap k R)
  haveI : IsIntegral (space R) := (affine_isIntegral_iff _).mpr inferInstance
  haveI : Smooth p := (HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMap k R))).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  let f := spec (algebraMap R R[X])
  have sq : IsPullback (parameter k R[X]) f (lineBase k) p :=
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPushout k R k[X] R[X])).flip
  let D : (space R).Opens := PrimeSpectrum.basicOpen d
  haveI : Nonempty D := ⟨⟨⟨⊥, inferInstance⟩, hd⟩⟩
  obtain ⟨c, hc⟩ := GeometricCohomology.FiniteProjection.avoids k (f t).asIdeal hP
  let s := spec (Polynomial.evalRingHom c)
  have hs : s ≫ f = 𝟙 _ := by
    rw [show s = spec _ from rfl, show f = spec _ from rfl, spec_comp,
      show (Polynomial.evalRingHom c).comp (algebraMap R R[X]) = RingHom.id R from
        RingHom.ext fun x => Polynomial.eval_C]
    exact Spec.map_id _
  apply line_local sq j D _ s hs hn
  · by_contra ht
    exact hc (h _ ht).2
  · intro y hy
    by_contra hh
    exact hy (h y hh).1

end
end ConjectureE.SheafLift.Purity
