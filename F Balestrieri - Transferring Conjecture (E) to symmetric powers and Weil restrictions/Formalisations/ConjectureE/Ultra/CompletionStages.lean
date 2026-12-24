import ConjectureE.Ultra.LocalStages
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.LocalField
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-! # Cyclic stages over finite extensions of number field completions -/

open LocalFieldTheory NumberField IsDedekindDomain Filter
open scoped ValuativeRel
namespace ConjectureE.Ultra
noncomputable section

set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 110000

theorem stages_of_extension (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    HasStages fun y : L => ∃ a : K, a ∈ 𝒪[K] ∧ algebraMap K L a = y := by
  letI : NontriviallyNormedField L := finiteExtensionSpectralNormedField K L
  letI : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
  haveI : IsNonarchimedeanLocalField L := finiteExtensionSpectralIsNonarchimedeanLocalField K L
  haveI : Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L) :=
    finiteExtensionSpectralValuation_hasExtension K L
  intro n d
  obtain ⟨S,hd,h⟩ := local_stages L n d
  refine ⟨S,hd,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact h _ (algebraMap 𝒪[K] 𝒪[L] ⟨a,ha⟩).property

variable {k : Type} [Field k] [NumberField k]

def IntegralAt (w : HeightOneSpectrum (𝓞 k)) {L : Type} [Field L]
    (j : w.adicCompletion k →+* L) (y : L) : Prop :=
  ∃ x ∈ w.adicCompletionIntegers k, j x = y

theorem stages_at (w : HeightOneSpectrum (𝓞 k)) {L : Type} [Field L]
    (j : w.adicCompletion k →+* L) (hj : j.Finite) :
    HasStages (IntegralAt w j) := by
  let K := w.adicCompletion k
  let v : Valuation K (WithZero (Multiplicative ℤ)) := Valued.v
  letI : ValuativeRel K := ClassFieldTheory.finitePlaceCompletionValuativeRel k w
  haveI : IsNonarchimedeanLocalField K :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField k w
  haveI : v.Compatible := Valuation.Compatible.ofValuation v
  letI : Algebra K L := j.toAlgebra
  haveI : FiniteDimensional K L := hj
  intro n d
  obtain ⟨S,hd,h⟩ := stages_of_extension K L n d
  refine ⟨S,hd,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine h _ ⟨x,?_,rfl⟩
  exact (Valuation.vle_one_iff (ValuativeRel.valuation K)).mp
    ((Valuation.vle_one_iff v).mpr
      ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 k) k w).mp hx))

theorem integral_cofinite (c : k) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 k) in cofinite,
      algebraMap k (w.adicCompletion k) c ∈ w.adicCompletionIntegers k :=
  (FiniteAdeleRing.algebraMap (𝓞 k) k c).2

end
end ConjectureE.Ultra
