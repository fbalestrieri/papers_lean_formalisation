import ConjectureE.GeometricCohomology.ChartPurity
import ConjectureE.GeometricCohomology.OpenDimension

/-! # Purity for Kummer classes on smooth varieties -/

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

/-- Compute the ideal of the boundary on an affine neighbourhood
and compare dimensions using its closed immersion. -/
theorem boundary_ideal (j : X ⟶ Y) [IsOpenImmersion j]
    {A : Type} [CommRing A] (b : space A ⟶ Y) [IsOpenImmersion b] :
    ∃ I : Ideal A, (∀ z : PrimeSpectrum A,
      z ∉ Set.range (pullback.snd j b) ↔ I ≤ z.asIdeal) ∧
      ringKrullDim (A ⧸ I) ≤ topologicalKrullDim ((Set.range j)ᶜ : Set Y) := by
  let Z : Set (PrimeSpectrum A) := b ⁻¹' (Set.range j)ᶜ
  let I := PrimeSpectrum.vanishingIdeal Z
  have hc : IsClosed Z := j.isOpenMap.isOpen_range.isClosed_compl.preimage b.continuous
  have he : PrimeSpectrum.zeroLocus (I : Set A) = Z :=
    (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).trans hc.closure_eq
  refine ⟨I, ?_, ?_⟩
  · intro z
    rw [Scheme.Pullback.range_snd]
    exact (show z ∈ Z ↔ z ∈ PrimeSpectrum.zeroLocus (I : Set A) by rw [he])
  let i := spec (Ideal.Quotient.mk I)
  haveI : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _
    Ideal.Quotient.mk_surjective
  have h : ∀ x : space (A ⧸ I), (i ≫ b) x ∈ (Set.range j)ᶜ := by
    intro x
    change i x ∈ Z
    rw [← he]
    intro a ha
    change Ideal.Quotient.mk I a ∈ x.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact x.asIdeal.zero_mem
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact IsInducing.topologicalKrullDim_le
    ((b.isOpenEmbedding.isInducing.comp i.isClosedEmbedding.isInducing).codRestrict h)

/-- Use the étale coordinates themselves to set the scalar action. -/
theorem from_coordinates [IsAlgClosed k]
    {A : Type} [CommRing A] {l : ℕ} (j : S ⟶ space A) [IsOpenImmersion j]
    (I : Ideal A) (hj : ∀ y : PrimeSpectrum A, y ∉ Set.range j ↔ I ≤ y.asIdeal)
    (m : PrimeSpectrum A) [m.asIdeal.IsMaximal] (f : MvPolynomial (Fin (l+1+1)) k →+* A)
    (hf : f.Etale) (hI : ringKrullDim (A ⧸ I) ≤ l)
    (hn : 0 < n) (x : H S n 2) : LocalExtension j hn x m := by
  let R := MvPolynomial (Fin (l+1+1)) k
  letI := f.toAlgebra
  haveI : Algebra.Etale R A := hf
  letI := Algebra.compHom A (algebraMap k R)
  haveI : IsScalarTower k R A := .of_algebraMap_eq fun _ => rfl
  haveI := Algebra.FiniteType.trans (R := k) (S := R) (A := A) inferInstance inferInstance
  have H := Projection.quasi_finite_dimension R A
  unfold R at H
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin] at H
  let g : MvPolynomial (Fin (l+1+1)) k →ₐ[k] A := IsScalarTower.toAlgHom k R A
  have hg : g.toRingHom.Etale := hf
  rw [MvPolynomial.aeval_unique g] at hg
  exact on_chart j I hj m _ hg H hI hn x

/-- Purity in degree two, extension part. Over an algebraically closed
field of characteristic zero, removing a closed subset of codimension
at least two from a smooth variety does not introduce new Kummer
classes. -/
theorem kummer_surjective [IsAlgClosed k] [IsIntegral Y] [NoetherianSpace Y]
    (p : Y ⟶ space k) [Smooth p] (j : X ⟶ Y) [IsOpenImmersion j] {l : ℕ}
    (hd : topologicalKrullDim Y = ↑(l+1+1))
    (hz : topologicalKrullDim ((Set.range j)ᶜ : Set Y) ≤ l)
    (hn : 0 < n) : Function.Surjective (rootsPullback j n 2) := by
  intro x
  apply extend_of_local p j hn x
  intro t ht _
  obtain ⟨A, b, _, d, hb, ⟨m, rfl⟩, _, hs⟩ := SmoothDimension.chart_dimension p t
  haveI : Nonempty (Spec A) := ⟨m⟩
  haveI : m.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal m).mp
    (preimage_closedPoints_subset b.isOpenEmbedding.injective b.continuous ht)
  obtain ⟨g, _, hg⟩ := hs.exists_etale_mvPolynomial
  haveI : Etale (spec g) := (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom g)).mpr hg
  have he : d = l+1+1 := Nat.cast_injective
    ((SmoothDimension.etale_dimension (spec g)).symm.trans ((GeometricCohomology.open_dimension p b).trans hd))
  subst d
  obtain ⟨I, hI, hl⟩ := boundary_ideal j b
  apply LocalExtension.of_chart (pullback.fst j b) b (pullback.snd j b) pullback.condition m
  exact from_coordinates _ I hI m g hg (hl.trans hz) hn _

end
end ConjectureE.SheafLift.Purity
