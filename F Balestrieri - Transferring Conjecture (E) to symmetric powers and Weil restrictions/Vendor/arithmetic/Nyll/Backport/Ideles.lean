/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2024 Salvatore Mercuri, María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri, María Inés de Frutos-Fernández
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Algebra.Group.Pi.Lemmas
@[expose] public section

open IsDedekindDomain
noncomputable section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

namespace IsDedekindDomain.FiniteAdeleRing
variable {R} in
@[simps!]
def ofAdicCompletion (v : HeightOneSpectrum R) : v.adicCompletion K →* FiniteAdeleRing R K :=
  letI := Classical.decEq (HeightOneSpectrum R)
  { toFun := RestrictedProduct.mulSingle (fun w : HeightOneSpectrum R ↦ w.adicCompletionIntegers K) v
    map_one' := RestrictedProduct.mulSingle_one _ _
    map_mul' x y := RestrictedProduct.mulSingle_mul (fun w : HeightOneSpectrum R ↦ w.adicCompletionIntegers K) v x y }

end IsDedekindDomain.FiniteAdeleRing

namespace NumberField
namespace InfiniteAdeleRing
variable {K} in
@[simps!]
def ofCompletion (v : InfinitePlace K) : v.Completion →* InfiniteAdeleRing K :=
  letI := Classical.decEq (InfinitePlace K)
  MonoidHom.mulSingle InfinitePlace.Completion v

end InfiniteAdeleRing
namespace AdeleRing

/-- `𝔸[R, K]` is notation for `NumberField.AdeleRing R K`. -/
scoped notation:max "𝔸[" R ", " K "]" => AdeleRing R K
/-- `𝔸[K]` is notation for `NumberField.AdeleRing (𝓞 K) K`. -/
scoped notation:max "𝔸[" K "]" => AdeleRing (𝓞 K) K

/-- The embedding of the completion `Kᵥ` at an infinite place `v` into the adele ring. -/
@[simps!]
def ofCompletion (v : InfinitePlace K) : v.Completion →* 𝔸[R, K] :=
  .prod (InfiniteAdeleRing.ofCompletion v) 1

/-- The embedding of the completion `Kᵥ` at a finite place `v` into the adele ring. -/
@[simps!]
def ofAdicCompletion (v : HeightOneSpectrum R) : v.adicCompletion K →* 𝔸[R, K] :=
  .prod 1 (FiniteAdeleRing.ofAdicCompletion K v)

end AdeleRing

open scoped AdeleRing

/-- The idele group is the group of units of the adele ring. -/
abbrev IdeleGroup := 𝔸[R, K]ˣ

namespace IdeleGroup

/-- The map from `Kˣ` to the idele group of `K`. The image is the subgroup of principal ideles. -/
@[simps!]
def unitEmbedding : Kˣ →* IdeleGroup R K :=
  Units.map (algebraMap K 𝔸[R, K]).toMonoidHom

/-- The map from the completion `Kᵥ` at an infinite place `v` to the idele group. -/
@[simps!]
def ofCompletion (v : InfinitePlace K) : v.Completionˣ →* IdeleGroup R K :=
  Units.map (AdeleRing.ofCompletion R K v)

/-- The map from the completion `Kᵥ` at a finite place `v` to the idele group. -/
@[simps!]
def ofAdicCompletion (v : HeightOneSpectrum R) : (v.adicCompletion K)ˣ →* IdeleGroup R K :=
  Units.map (AdeleRing.ofAdicCompletion R K v)

/-- The subgroup of principal ideles `(x)ᵥ` where `x ∈ Kˣ`. -/
abbrev principalSubgroup : Subgroup (IdeleGroup R K) :=
  (IdeleGroup.unitEmbedding R K).range

end IdeleGroup

/-- The idele class group is the quotient of the idele group by the subgroup of principal ideles. -/
abbrev IdeleClassGroup := IdeleGroup R K ⧸ IdeleGroup.principalSubgroup R K

namespace IdeleClassGroup

/-- The map from the completion `Kᵥ` at an infinite place `v` to the idele class group. -/
@[simps!]
def ofCompletion (v : InfinitePlace K) : v.Completionˣ →* IdeleClassGroup R K :=
  (QuotientGroup.mk' (IdeleGroup.principalSubgroup R K)).comp (IdeleGroup.ofCompletion R K v)

/-- The map from the completion `Kᵥ` at a finite place `v` to the idele class group. -/
@[simps!]
def ofAdicCompletion (v : HeightOneSpectrum R) : (v.adicCompletion K)ˣ →* IdeleClassGroup R K :=
  (QuotientGroup.mk' (IdeleGroup.principalSubgroup R K)).comp (IdeleGroup.ofAdicCompletion R K v)

end IdeleClassGroup
end NumberField
