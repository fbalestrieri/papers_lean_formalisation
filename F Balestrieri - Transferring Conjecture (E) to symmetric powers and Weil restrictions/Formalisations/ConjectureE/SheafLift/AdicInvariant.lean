import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.RestrictionDegree
import ConjectureE.Adelic.CanonicalInvariants

/-! # Norms and Brauer invariants of finite completions -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option synthInstance.maxHeartbeats 14000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

open NumberField IsDedekindDomain ClassFieldTheory FieldCohomology
open GlobalClassFieldTheory.Reciprocity
open scoped NNReal

attribute [local instance high] FinitePlaces.nontriviallyNormed

open FinitePlaces renaming Completion → CompAt
open FinitePlaces

theorem norm_compatible (v : FinitePlace K) (w : FinitePlace E)
    (a : CompAt v →+* CompAt w) (ha : Continuous a) (x : CompAt v) :
    ‖x‖ ≤ 1 ↔ ‖a x‖ ≤ 1 := by
  have hn : (place (RingHom.id (CompAt v))).IsNontrivial := by
    obtain ⟨y,hy,h⟩ := finite_nontrivial v
    exact ⟨algebraMap K (CompAt v) y,
      (map_ne_zero_iff _ (algebraMap K (CompAt v)).injective).mpr hy,
      (norm_map v y).trans_ne h⟩
  have H : (place (RingHom.id (CompAt v))).IsEquiv (place a) := by
    apply AbsoluteValue.isEquiv_of_lt_one_imp hn
    intro y hy
    change ‖a y‖ < 1
    rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
    have h := (ha.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖y‖ < 1 from hy))
    simpa only [Function.comp_def,map_zero,map_pow] using h
  exact H.le_one_iff

abbrev adicRel (v : FinitePlace K) := finitePlaceCompletionValuativeRel K v.maximalIdeal

theorem norm_valuation (v : FinitePlace K) (x : CompAt v) :
    letI := adicRel v
    ValuativeRel.valuation (CompAt v) x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  letI := adicRel v
  let ν : Valuation (CompAt v) (WithZero (Multiplicative ℤ)) := Valued.v
  letI : ν.Compatible := Valuation.Compatible.ofValuation ν
  rw [(ValuativeRel.isEquiv (ValuativeRel.valuation (CompAt v)) ν).le_one_iff_le_one]
  exact ⟨norm_le_one_of_mem_adicCompletionIntegers v.maximalIdeal,
    mem_adicCompletionIntegers_of_norm_le_one v.maximalIdeal⟩

theorem adic_extension (v : FinitePlace K) (w : FinitePlace E)
    [Algebra (CompAt v) (CompAt w)]
    (h : Continuous (algebraMap (CompAt v) (CompAt w))) :
    letI := adicRel v
    letI := adicRel w
    (ValuativeRel.valuation (CompAt v)).HasExtension
      (ValuativeRel.valuation (CompAt w)) := by
  letI := adicRel v
  letI := adicRel w
  constructor
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  exact (norm_valuation v x).trans ((norm_compatible v w _ h x).trans
    (norm_valuation w _).symm)

open ClassFieldTheory.Brauer

theorem local_iso {F L : Type} [Field F] [Field L]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero F]
    (e : F ≃+* L)
    (h : ∀ a, ValuativeRel.valuation F a ≤ 1 ↔ ValuativeRel.valuation L (e a) ≤ 1)
    (x : Br F) : localBrauerInvariantEquiv L (restrictEquiv e x) =
      localBrauerInvariant F x := by
  letI : Algebra F L := e.toRingHom.toAlgebra
  have he : Function.Bijective (algebraMap F L) := e.bijective
  haveI : Module.Finite F L := Module.Finite.of_surjective
    (Algebra.linearMap _ _) he.surjective
  haveI : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := by
    constructor
    rw [Valuation.isEquiv_iff_val_le_one]
    intro a
    exact h a
  have H := localBrauerInvariant_restrict F L x
  rw [Module.finrank_of_bijective_algebraMap he,one_smul] at H
  exact H

theorem norm_normal (v : FinitePlace K)
    (x : (NumberField.HeightOneSpectrum.adicAbv K v.maximalIdeal).Completion) :
    letI := finitePlaceLocalArtinCompletionValuativeRel v.maximalIdeal
    ValuativeRel.valuation _ x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  letI := finitePlaceLocalArtinCompletionValuativeRel v.maximalIdeal
  let V := NumberField.HeightOneSpectrum.adicAbv K v.maximalIdeal
  letI : Valued V.Completion ℝ≥0 := finitePlaceArtinCompletionValued V
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v.maximalIdeal)
  let ν : Valuation V.Completion ℝ≥0 := Valued.v
  letI : ν.Compatible := Valuation.Compatible.ofValuation ν
  exact (ValuativeRel.isEquiv (ValuativeRel.valuation _) ν).le_one_iff_le_one

theorem adic_invariant (v : FinitePlace K) (x : Br (CompAt v)) :
    letI := adicRel v
    letI := finitePlaceCompletionIsNonarchimedeanLocalField K v.maximalIdeal
    finitePlaceBrauerInvariantEquiv K v.maximalIdeal x =
      localBrauerInvariant (CompAt v) x := by
  letI := adicRel v
  letI := finitePlaceCompletionIsNonarchimedeanLocalField K v.maximalIdeal
  letI := finitePlaceLocalArtinCompletionValuativeRel v.maximalIdeal
  letI := finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v.maximalIdeal
  rw [finitePlaceBrauerInvariantEquiv_apply]
  apply local_iso
  intro a
  exact (norm_valuation v a).trans ((finitePlaceCompletionAlgEquiv_symm_norm
    v.maximalIdeal a) ▸ (norm_normal v _).symm)

end
end ConjectureE.SheafLift.Third
