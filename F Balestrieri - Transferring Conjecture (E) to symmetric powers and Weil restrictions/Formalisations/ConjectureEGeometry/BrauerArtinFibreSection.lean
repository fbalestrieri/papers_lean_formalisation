import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Sections of étale covers on the local factors of a geometric fibre

A nonempty affine étale scheme over an Artinian local ring with algebraically
closed residue field has a section. This applies over the nonreduced local
factors of a finite geometric fibre, including ramified fibres.
-/
namespace ConjectureEGeometry.EtaleBrauer
open IsLocalRing
noncomputable section
universe u
attribute [local instance] Ideal.Quotient.field

/-- A residue-field section of an étale cover lifts across all nilpotents of
an Artinian local ring. -/
theorem lift_artin_local_section (B C : Type u) [CommRing B] [IsArtinianRing B]
    [IsLocalRing B] [CommRing C] [Algebra B C] [Algebra.FormallySmooth B C]
    (s : C →ₐ[B] B ⧸ maximalIdeal B) : ∃ t : C →ₐ[B] B, (Ideal.Quotient.mkₐ B (maximalIdeal B)).comp t = s :=
  Algebra.FormallySmooth.exists_lift _ ((isArtinianRing_iff_isNilpotent_maximalIdeal B).mp inferInstance) s

/-- A nonempty affine étale cover of an Artinian local ring with algebraically
closed residue field has an actual algebra retraction. -/
theorem artin_local_etale_section (B C : Type u) [CommRing B] [IsArtinianRing B] [IsLocalRing B]
    [IsAlgClosed (ResidueField B)] [CommRing C] [Nontrivial C] [Algebra B C] [Algebra.Etale B C] :
    Nonempty (C →ₐ[B] B) := by
  obtain ⟨P,hP⟩ := Ideal.exists_maximal C
  letI : P.IsMaximal := hP
  haveI : P.LiesOver (maximalIdeal B) := ⟨(eq_maximalIdeal (inferInstance : (P.under B).IsMaximal)).symm⟩
  let F := C ⧸ P
  let k := B ⧸ maximalIdeal B
  haveI : Algebra.FiniteType B F := (inferInstance : Algebra.FiniteType B C).trans (inferInstance : Algebra.FiniteType C F)
  haveI : Module.Finite B F := finite_of_finite_type_of_isJacobsonRing B F
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite B k F
  haveI : IsAlgClosed k := inferInstanceAs (IsAlgClosed (ResidueField B))
  let e : k ≃ₐ[B] F := AlgEquiv.ofBijective (IsScalarTower.toAlgHom B k F)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))
  obtain ⟨t,_⟩ := lift_artin_local_section B C (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ B P))
  exact ⟨t⟩

open scoped TensorProduct
/-- A surjective affine étale covering of any finite scheme over an
algebraically closed field has a section, without a reducedness hypothesis.
Apply local lifting independently to the factors and take their product. -/
theorem finite_geometric_fibre_section (k B C : Type u) [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Module.Finite k B] [CommRing C] [Algebra B C]
    [Algebra.Etale B C] [Module.FaithfullyFlat B C] : Nonempty (C →ₐ[B] B) := by
  haveI : IsArtinianRing B := isArtinian_of_tower k inferInstance
  let maps (m : MaximalSpectrum B) : C →ₐ[B] Localization.AtPrime m.asIdeal := by
    let T := Localization.AtPrime m.asIdeal
    let L := ResidueField T
    haveI : Module.Finite B T := Module.Finite.of_surjective (Algebra.linearMap B T)
      (IsArtinianRing.localization_surjective m.asIdeal.primeCompl T)
    haveI : Module.Finite k T := Module.Finite.trans B T
    haveI : Module.Finite k L := Module.Finite.trans T L
    haveI : IsAlgClosed L := IsAlgClosed.of_ringEquiv k L
      (RingEquiv.ofBijective (algebraMap k L) IsAlgClosed.algebraMap_bijective_of_isIntegral)
    haveI : IsArtinianRing T := IsArtinianRing.localization_artinian m.asIdeal.primeCompl T
    haveI : Nontrivial (T ⊗[B] C) := (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_left (N := C) B T).mpr inferInstance
    let t := (artin_local_etale_section T (T ⊗[B] C)).some
    exact (t.restrictScalars B).comp Algebra.TensorProduct.includeRight
  exact ⟨(MaximalSpectrum.toPiLocalizationEquiv B).symm.toAlgHom.comp (Pi.algHom B _ maps)⟩

end
end ConjectureEGeometry.EtaleBrauer
