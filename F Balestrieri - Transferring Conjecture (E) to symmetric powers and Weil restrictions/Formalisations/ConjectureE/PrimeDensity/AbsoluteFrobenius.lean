import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.NumberField.Basic

/-! # Frobenius elements in infinite Galois extensions -/

open NumberField
namespace ConjectureE.PrimeDensity
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

section Profinite

variable {R S G : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
    [TopologicalSpace S] [DiscreteTopology S] [ContinuousSMul G S]
    [Algebra.IsInvariant R S G]

attribute [local instance] Ideal.Quotient.field

/-- Profinite version of mathlib's Frobenius existence theorem. Only the
residue field of the base needs to be finite. -/
theorem profinite_frobenius (Q : Ideal S) [Q.IsMaximal] [Finite (R ⧸ Q.under R)] :
    ∃ σ : G, IsArithFrobAt R σ Q := by
  let P := Q.under R
  haveI : P.IsMaximal := Ideal.Quotient.maximal_of_isField _
    (Finite.isField_of_domain (R ⧸ P))
  haveI := Algebra.IsInvariant.isIntegral_of_profinite (G := G) (A := R) (B := S)
  haveI : Algebra.IsIntegral (R ⧸ P) (S ⧸ Q) := Algebra.IsIntegral.quotient
  haveI : PerfectField (S ⧸ Q) := Algebra.IsAlgebraic.perfectField (K := R ⧸ P)
  obtain ⟨p,hp⟩ := CharP.exists (R ⧸ P)
  letI := Fintype.ofFinite (R ⧸ P)
  obtain ⟨k,hp',hk⟩ := FiniteField.card (R ⧸ P) p
  haveI := CharP.of_ringHom_of_ne_zero (algebraMap (R ⧸ P) (S ⧸ Q)) p hp'.ne_zero
  haveI : ExpChar (S ⧸ Q) p := .prime hp'
  let a : (S ⧸ Q) ≃ₐ[R ⧸ P] S ⧸ Q := {
    __ := iterateFrobeniusEquiv (S ⧸ Q) p k
    commutes' r := by
      dsimp [iterateFrobenius_def]
      rw [← map_pow,← hk,FiniteField.pow_card] }
  obtain ⟨σ,hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P Q a
  refine ⟨σ,fun x => ?_⟩
  rw [← Ideal.Quotient.eq,Nat.card_eq_fintype_card,hk]
  exact DFunLike.congr_fun hσ (Ideal.Quotient.mk Q x)

end Profinite

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem integers_invariant (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := by
  constructor
  intro b h
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (b : L)).mpr
    fun σ => congrArg (algebraMap (𝓞 L) L) (h σ)
  have hi : IsIntegral ℤ a := (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
    (by rw [ha]; exact b.isIntegral_coe)
  exact ⟨⟨a,hi⟩,RingOfIntegers.ext ha⟩

theorem integers_continuous (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [TopologicalSpace (𝓞 L)] [DiscreteTopology (𝓞 L)] :
    ContinuousSMul Gal(L/K) (𝓞 L) := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  have eq : (MulAction.stabilizer Gal(L/K) x : Set Gal(L/K)) =
      (MulAction.stabilizer Gal(L/K) (x : L) : Set Gal(L/K)) := by
    ext σ
    exact ⟨fun h => congrArg (algebraMap (𝓞 L) L) h,fun h => RingOfIntegers.ext h⟩
  rw [eq]
  exact stabilizer_isOpen_of_isIntegral _

/-- A lift of the arithmetic Frobenius of a finite residue field to
the absolute Galois group. The chosen prime need not be unramified. -/
theorem absolute_frobenius (K : Type) [Field K] [Algebra K L] [IsGalois K L]
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Finite (𝓞 K ⧸ Q.under (𝓞 K))] :
    ∃ σ : Gal(L/K), ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ∈ Q := by
  letI : TopologicalSpace (𝓞 L) := ⊥
  haveI : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  haveI := integers_continuous K L
  haveI := integers_invariant K L
  haveI : SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) := by
    constructor
    intro σ a b
    exact map_smul (RingOfIntegers.mapAlgHom σ).toLinearMap a b
  exact profinite_frobenius (R := 𝓞 K) (G := Gal(L/K)) Q

/-- The arithmetic Frobenius over a rational prime. -/
theorem rational_frobenius [Algebra ℚ L] [IsGalois ℚ L] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Finite (ℤ ⧸ Q.under ℤ)] :
    ∃ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q := by
  letI : TopologicalSpace (𝓞 L) := ⊥
  haveI : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  haveI := integers_continuous ℚ L
  haveI : Algebra.IsInvariant ℤ (𝓞 L) Gal(L/ℚ) := by
    constructor
    intro b h
    obtain ⟨a,rfl⟩ := (integers_invariant ℚ L).isInvariant b h
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral a.isIntegral_coe
    refine ⟨z,RingOfIntegers.ext ?_⟩
    change algebraMap (𝓞 L) L (algebraMap ℤ (𝓞 L) z) = algebraMap ℚ L (algebraMap (𝓞 ℚ) ℚ a)
    rw [← hz,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  exact profinite_frobenius (R := ℤ) (G := Gal(L/ℚ)) Q

end
end ConjectureE.PrimeDensity
