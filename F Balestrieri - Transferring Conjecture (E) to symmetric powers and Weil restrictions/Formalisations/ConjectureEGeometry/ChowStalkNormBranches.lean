import ConjectureEGeometry.ChowStalkNorm

/-! # Orders at the closed points of a finite curve algebra

For a finite algebra B over the local base A, each local factor of B/bB is the
corresponding quotient of the localization of B. Summing the local orders with
their residue degrees gives the A-length of B/bB.
-/
open AlgebraicGeometry IsLocalRing
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
universe u v w z
variable (A : Type u) [CommRing A]
variable (B : Type v) [CommRing B] [Algebra A B]
attribute [local instance] Ideal.Quotient.field Classical.decEq

private theorem length_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  apply WithBot.coe_injective
  rw [Module.coe_length,Module.coe_length]
  exact Order.krullDim_eq_of_orderIso (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm

/-- The maximal ideal of B corresponding to a point of the zero scheme of I. -/
abbrev overPoint (I : Ideal B) (m : MaximalSpectrum (B ⧸ I)) := m.asIdeal.under B

instance (I : Ideal B) (m : MaximalSpectrum (B ⧸ I)) : (overPoint B I m).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- Localization commutes with the quotient by I, at the preimage of a
specified maximal ideal of B/I. -/
def sectionFactorEquiv (I : Ideal B) (m : MaximalSpectrum (B ⧸ I)) :
    Localization.AtPrime m.asIdeal ≃ₐ[B ⧸ I]
      (Localization.AtPrime (overPoint B I m)) ⧸ I.map (algebraMap B (Localization.AtPrime (overPoint B I m))) := by
  let P := overPoint B I m
  let S := Localization.AtPrime P
  let Q := S ⧸ I.map (algebraMap B S)
  have he : Algebra.algebraMapSubmonoid (B ⧸ I) P.primeCompl = m.asIdeal.primeCompl :=
    Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective m.asIdeal P Ideal.Quotient.mk_surjective
  haveI : IsLocalization m.asIdeal.primeCompl Q := he ▸ inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid (B ⧸ I) P.primeCompl) Q)
  exact IsLocalization.algEquiv m.asIdeal.primeCompl _ Q

/-- The length of the local factor cut out by b equals its order in the
original curve algebra stalk, with no regularity or normality assumption. -/
theorem factor_length_eq_ord (b : B) (m : MaximalSpectrum (B ⧸ Ideal.span {b})) :
    Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal) =
      Ring.ord (Localization.AtPrime (overPoint B (Ideal.span {b}) m)) (algebraMap B _ b) := by
  let I := Ideal.span {b}
  let S := Localization.AtPrime (overPoint B I m)
  let e := sectionFactorEquiv B I m
  rw [length_ringEquiv e.toRingEquiv, ← Module.length_eq_of_surjective (S := S) Ideal.Quotient.mk_surjective]
  change Module.length S (S ⧸ (Ideal.span {b}).map (algebraMap B S)) = Ring.ord S _
  rw [Ideal.map_span,Set.image_singleton]; rfl

/-- The geometric residue field in the factor of B/I is the residue field
of the corresponding closed point of B, compatibly over A. -/
theorem factor_residue_length (I : Ideal B) (m : MaximalSpectrum (B ⧸ I)) :
    Module.length A (ResidueField (Localization.AtPrime m.asIdeal)) = Module.length A (B ⧸ overPoint B I m) := by
  let P := overPoint B I m
  let S := Localization.AtPrime m.asIdeal
  let r : ((B ⧸ I) ⧸ m.asIdeal) ≃ₐ[B ⧸ I] ResidueField S :=
    { IsLocalization.AtPrime.equivQuotMaximalIdeal m.asIdeal S with commutes' := fun _ => rfl }
  let j := (Ideal.Quotient.mk m.asIdeal).comp (Ideal.Quotient.mk I)
  have kj : RingHom.ker j = P := by
    change RingHom.ker ((Ideal.Quotient.mk m.asIdeal).comp (Ideal.Quotient.mk I)) = _
    rw [← RingHom.comap_ker,Ideal.mk_ker]; rfl
  let q := (Ideal.quotEquivOfEq kj.symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := j) (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
  let e : (B ⧸ P) ≃ₐ[B] ((B ⧸ I) ⧸ m.asIdeal) := { q with commutes' := fun _ => rfl }
  exact (r.restrictScalars A).toLinearEquiv.length_eq.symm.trans (e.restrictScalars A).toLinearEquiv.length_eq.symm

variable [IsLocalRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [IsDomain B] [Module.Finite A B]

omit [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [IsDomain B] in
/-- The length over the local base of the residue field is the degree of
its extension of the base residue field. -/
theorem residue_length_eq_inertia (P : Ideal B) [P.IsMaximal] :
    Module.length A (B ⧸ P) = (maximalIdeal A).inertiaDeg P := by
  haveI : P.LiesOver (maximalIdeal A) := ⟨(eq_maximalIdeal (inferInstance : (P.under A).IsMaximal)).symm⟩
  rw [Ideal.inertiaDeg_algebraMap, Module.length_eq_of_surjective (M := B ⧸ P)
    (show Function.Surjective (algebraMap A (A ⧸ maximalIdeal A)) from Ideal.Quotient.mk_surjective), Module.length_eq_finrank]

include A in
omit [IsLocalRing A] in
private theorem artinianSectionAlgebra (b : B) (hb : b ≠ 0) : IsArtinianRing (B ⧸ Ideal.span {b}) := by
  obtain ⟨_,h⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp (finiteLength_section A B b hb)
  haveI := h
  exact isArtinian_of_tower A inferInstance

/-- The local-ring formula for a section expressed on the closed points of its
zero locus, with the residue-field degree weights over the local base. -/
def sectionOrders (b : B) (hb : b ≠ 0) : ℕ∞ :=
  letI := artinianSectionAlgebra A B b hb
  letI : Fintype (MaximalSpectrum (B ⧸ Ideal.span {b})) := Fintype.ofFinite _
  ∑ m : MaximalSpectrum (B ⧸ Ideal.span {b}),
    let P := overPoint B (Ideal.span {b}) m
    Ring.ord (Localization.AtPrime P) (algebraMap B _ b) * (maximalIdeal A).inertiaDeg P

/-- The A-length of B/b is the sum of the weighted orders on the original
possibly singular source B. -/
theorem length_eq_sectionOrders (b : B) (hb : b ≠ 0) :
    Module.length A (B ⧸ Ideal.span {b}) = sectionOrders A B b hb := by
  letI := artinianSectionAlgebra A B b hb
  classical
  rw [length_eq_branchSum,branchSum,sectionOrders]
  apply Finset.sum_congr rfl
  intro m _
  rw [factor_length_eq_ord B b m,factor_residue_length A B (Ideal.span {b}) m, residue_length_eq_inertia]

end
end ConjectureEGeometry.ChowFiniteOrder
