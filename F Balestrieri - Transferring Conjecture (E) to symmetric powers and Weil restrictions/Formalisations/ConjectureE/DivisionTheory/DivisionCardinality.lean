import ConjectureE.ComparisonTheory.GeometricKummerFiniteness
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Algebra.AlgebraicCard

/-! # Field embeddings for arbitrary places and generic fibres -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory.Division
open Hypersurface Infinitesimal ProjectiveSpace SheafLift
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.AffineCover
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A]
    {k E F : Type} [Field k] [Field E] [Field F] {m n r : ℕ}
local notation "pt" K:arg => Spec (CommRingCat.of K)

open Cardinal
open scoped Cardinal LocalApproximation

theorem finite_type_card {R : Type} [CommRing R] (hk : #k ≤ 𝔠) (f : k →+* R)
    (hf : f.FiniteType) : #R ≤ 𝔠 := by
  letI : Algebra k R := f.toAlgebra
  obtain ⟨n,g,hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (RingHom.finiteType_algebraMap.mp (show (algebraMap k R).FiniteType from hf))
  exact (mk_le_of_surjective hg).trans (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le hk (mk_le_aleph0.trans aleph0_le_continuum)) aleph0_le_continuum))

theorem card_extension [Algebra k E] [Algebra.IsAlgebraic k E] (hk : #k ≤ 𝔠) : #E ≤ 𝔠 := by
  let t (z : E) : {x : E // IsAlgebraic k x} := ⟨z,Algebra.IsAlgebraic.isAlgebraic _⟩
  have ht : Function.Injective t := fun _ _ h => congrArg Subtype.val h
  exact (mk_le_of_injective ht).trans ((Algebraic.cardinalMk_le_max k E).trans
    (max_le hk aleph0_le_continuum))

theorem card_function [IsIntegral X] (p : X ⟶ pt k) [LocallyOfFiniteType p] (hk : #k ≤ 𝔠) :
    #X.functionField ≤ 𝔠 := by
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  haveI : Nonempty U := ⟨⟨_,hx⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen X U hu
  rw [IsFractionRing.cardinalMk Γ(X,U)]
  obtain ⟨f,he⟩ := sp_surjective (hu.fromSpec ≫ p)
  apply finite_type_card hk f
  apply HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom f) |>.mp
  rw [show Spec.map _ = hu.fromSpec ≫ p from he]
  infer_instance

theorem embed_complex [CharZero k] (hk : #k ≤ 𝔠) :
    Nonempty (k →+* ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hc : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact aleph0_lt_continuum
  have h : #s ≤ #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
      ht mk_le_aleph0 hc]
    rw [mk_complex]
    exact (mk_subtype_le _).trans hk
  obtain ⟨e⟩ := (le_def ..).mp h
  let R := Algebra.adjoin ℚ (Set.range (Subtype.val : s → k))
  let a := (ht.1.comp e e.injective).aevalEquiv
  let f : R →+* ℂ := a.toAlgHom.toRingHom |>.comp hs.1.aevalEquiv.symm.toRingEquiv.toRingHom |>
    (algebraMap (Algebra.adjoin ℚ (Set.range ((Subtype.val : t → ℂ) ∘ e))) ℂ).comp
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (a.injective.comp hs.1.aevalEquiv.symm.injective)
  letI : Algebra R ℂ := f.toAlgebra
  haveI : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective ..).mpr hf
  haveI := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : k →ₐ[R] ℂ).toRingHom⟩

end
end ConjectureE.DivisionTheory.Division
