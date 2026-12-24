import ConjectureE.Projection.DistinguishedFibre
import ConjectureE.Projection.StationaryCoordinates
import Mathlib.RingTheory.RingHom.Etale

/-! # A pointed étale projection finite on a given subscheme -/

open Polynomial
namespace ConjectureE.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {D S : Type} [CommRing D] [CommRing S] [Algebra k S] [Algebra k D]

theorem flat_of_etale_at (S : Type) [CommRing S] [Algebra S A]
    [Algebra.FinitePresentation S A] (m : Ideal A) [m.IsPrime]
    [Algebra.IsEtaleAt S m] : Module.Flat S (Localization.AtPrime m) := by
  obtain ⟨a,ha,H⟩ := Algebra.exists_etale_of_isEtaleAt (R := S) m
  let L := Localization.AtPrime m
  let B := Localization.Away a
  have h : Submonoid.powers a ≤ m.primeCompl := Submonoid.powers_le.mpr ha
  letI := IsLocalization.localizationAlgebraOfSubmonoidLe B L _ _ h
  haveI := IsLocalization.localization_isScalarTower_of_submonoid_le B L _ _ h
  haveI := IsLocalization.isLocalization_of_submonoid_le B L _ _ h
  haveI : IsScalarTower S B L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S A L,IsScalarTower.algebraMap_apply S A B,
      IsScalarTower.algebraMap_apply A B L]
  haveI : Module.Flat S B := Algebra.Smooth.flat S B
  haveI : Module.Flat B L := IsLocalization.flat L (m.primeCompl.map (algebraMap A B))
  exact Module.Flat.trans S B L

variable {ι : Type}

/-- Étale coordinates on a localization give a smooth algebra over
the ground field. -/
theorem coordinate_smooth (v : ι → A)
    (hv : (MvPolynomial.aeval (R := k) v).toRingHom.FormallyEtale) :
    Algebra.FormallySmooth k A := by
  let f := MvPolynomial.aeval (R := k) v
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  haveI : Algebra.FormallyEtale (MvPolynomial ι k) A := hv
  exact Algebra.FormallySmooth.comp k (MvPolynomial ι k) A

theorem etale_at_coordinates [Finite ι] (v w : ι → A)
    (hv : (MvPolynomial.aeval (R := k) v).toRingHom.Etale)
    (m : Ideal A) [m.IsPrime] (hw : ∀ i, Stationary k m (w i - v i)) :
    ((algebraMap A (Localization.AtPrime m)).comp
      (MvPolynomial.aeval (R := k) w).toRingHom).FormallyEtale := by
  let L := Localization.AtPrime m
  let q := IsScalarTower.toAlgHom k A L
  have hq : q.toRingHom.FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_isLocalization m.primeCompl)
  have he : (MvPolynomial.aeval (R := k) v).toRingHom.FormallyEtale := by
    letI := (MvPolynomial.aeval (R := k) v).toRingHom.toAlgebra
    haveI : Algebra.Etale (MvPolynomial ι k) A := hv
    exact (inferInstance : Algebra.FormallyEtale (MvPolynomial ι k) A)
  have h : (q.comp (MvPolynomial.aeval v)).toRingHom.FormallyEtale := he.comp hq
  rw [MvPolynomial.comp_aeval] at h
  haveI := coordinate_smooth _ h
  change (q.comp (MvPolynomial.aeval w)).toRingHom.FormallyEtale
  rw [MvPolynomial.comp_aeval]
  apply stationary_coordinates _ _ h
  intro i
  rw [← map_sub]
  exact (hw i).map q Localization.AtPrime.under_maximalIdeal.ge

theorem pointed_projection {n : ℕ} [CharZero k] [Algebra.FiniteType k A]
    (v : Fin (n+1) → A) (hv : (MvPolynomial.aeval (R := k) v).toRingHom.Etale)
    (I m : Ideal A) [m.IsMaximal] (hi : I ≤ m)
    (hd : ringKrullDim (A ⧸ I) ≤ n) :
    ∃ f : MvPolynomial (Fin (n+1)) k →ₐ[k] A, Distinguished I m f ∧
      ((algebraMap A (Localization.AtPrime m)).comp f.toRingHom).FormallyEtale := by
  obtain ⟨w,hw,h⟩ := finite_distinguished (k := k) I m hi hd v
  exact ⟨_,h,etale_at_coordinates v w hv m hw⟩

end
end ConjectureE.Projection
