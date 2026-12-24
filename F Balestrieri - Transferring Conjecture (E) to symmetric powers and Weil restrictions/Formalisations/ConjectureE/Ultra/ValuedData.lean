import ConjectureE.Ultra.CompletionStages

/-! # Valued fields witnessing a failure of the prime degree comparison -/

open Filter
open LocalFieldTheory NumberField IsDedekindDomain
open scoped ValuativeRel
namespace ConjectureE.Ultra

noncomputable section

set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 115000

structure ValuedData (L : Type) [Field L] where
  A : Type
  [ring : CommRing A]
  [dom : IsDomain A]
  [val : ValuationRing A]
  [hens : HenselianLocalRing A]
  [alg : Algebra A L]
  [frac : IsFractionRing A L]
  [finite : Finite (IsLocalRing.ResidueField A)]

attribute [instance] ValuedData.ring ValuedData.dom ValuedData.val ValuedData.hens
  ValuedData.alg ValuedData.frac ValuedData.finite

def ValuedData.Contains {L : Type} [Field L] (D : ValuedData L) (x : L) :=
  x ∈ (algebraMap D.A L).range

theorem data_of_extension (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ D : ValuedData L, ∀ a : K, a ∈ 𝒪[K] → D.Contains (algebraMap K L a) := by
  letI : NontriviallyNormedField L := finiteExtensionSpectralNormedField K L
  letI : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
  haveI : IsNonarchimedeanLocalField L := finiteExtensionSpectralIsNonarchimedeanLocalField K L
  haveI : Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L) :=
    finiteExtensionSpectralValuation_hasExtension K L
  refine ⟨{A := 𝒪[L],hens := henselian_integers L},fun a ha => ?_⟩
  exact ⟨algebraMap 𝒪[K] 𝒪[L] ⟨a,ha⟩,rfl⟩

variable {k : Type} [Field k] [NumberField k]

theorem data_at (w : HeightOneSpectrum (𝓞 k)) (L : Type) [Field L]
    (j : w.adicCompletion k →+* L) (hj : j.Finite) :
    ∃ D : ValuedData L, ∀ a : w.adicCompletion k, a ∈ w.adicCompletionIntegers k →
      D.Contains (j a) := by
  let K := w.adicCompletion k
  let v : Valuation K (WithZero (Multiplicative ℤ)) := Valued.v
  letI : ValuativeRel K := ClassFieldTheory.finitePlaceCompletionValuativeRel k w
  haveI : IsNonarchimedeanLocalField K :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField k w
  haveI : v.Compatible := Valuation.Compatible.ofValuation v
  letI : Algebra K L := j.toAlgebra
  haveI : FiniteDimensional K L := hj
  obtain ⟨D,hD⟩ := data_of_extension K L
  refine ⟨D,fun x hx => hD x ?_⟩
  exact (Valuation.vle_one_iff (ValuativeRel.valuation K)).mp
    ((Valuation.vle_one_iff v).mpr
      ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 k) k w).mp hx))

def IntegralConstant (w : HeightOneSpectrum (𝓞 k)) (c : k) : Prop :=
  algebraMap k (w.adicCompletion k) c ∈ w.adicCompletionIntegers k

theorem integral_constants (c : k) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 k) in cofinite, IntegralConstant w c := integral_cofinite c

end
end ConjectureE.Ultra
