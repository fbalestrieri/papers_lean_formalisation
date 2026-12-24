/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.ExtensionIndex
public import Nyll.Backport.RingTheory.DedekindDomain.AdicValuation.Ramification

/-!
# The canonical map between adic completions

A finite place above a base finite place determines the continuous
extension of the number-field algebra map to their concrete adic
completions.
-/



@[expose] public section

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

universe u v w

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

/-- The canonical map between adic completions at a finite place and a
chosen place above it.  It is obtained by completing the algebra map
between the corresponding valued copies of the number fields. -/
noncomputable def finitePlaceAdicCompletionMap
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    w.adicCompletion K →+* W.1.adicCompletion L := by
  letI : W.1.asIdeal.LiesOver w.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  exact UniformSpace.Completion.mapRingHom
    (algebraMap (WithVal (w.valuation K)) (WithVal (W.1.valuation L)))
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver K L w W.1).continuous

/-- On the dense copy of the base field, the canonical map of adic
completions is the original field embedding. -/
theorem finitePlaceAdicCompletionMap_coe
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : K) :
    finitePlaceAdicCompletionMap K L w W
        (x : w.adicCompletion K) =
      (algebraMap K L x : W.1.adicCompletion L) := by
  let : W.1.asIdeal.LiesOver w.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  change
    UniformSpace.Completion.mapRingHom
        (algebraMap
          (WithVal (w.valuation K))
          (WithVal (W.1.valuation L)))
        (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver
          K L w W.1).continuous
        ((WithVal.equiv (w.valuation K)).symm x :
          (w.valuation K).Completion) =
      ((algebraMap
        (WithVal (w.valuation K))
        (WithVal (W.1.valuation L)))
        ((WithVal.equiv (w.valuation K)).symm x) :
          (W.1.valuation L).Completion)
  rw [UniformSpace.Completion.mapRingHom_coe]

/-- The canonical map of adic completions is compatible with the original
number-field tower. -/
theorem finitePlaceAdicCompletionMap_isScalarTower
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    let _ : Algebra (w.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L w W).toAlgebra
    IsScalarTower K (w.adicCompletion K) (W.1.adicCompletion L) := by
  intro completionAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change
    (algebraMap K (W.1.adicCompletion L)) x =
      finitePlaceAdicCompletionMap K L w W
        (x : w.adicCompletion K)
  rw [finitePlaceAdicCompletionMap_coe K L w W x]
  exact IsScalarTower.algebraMap_apply K L (W.1.adicCompletion L) x

/-- The canonical map between the two adic completions is continuous. -/
theorem finitePlaceAdicCompletionMap_continuous
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    Continuous (finitePlaceAdicCompletionMap K L w W) := by
  let : W.1.asIdeal.LiesOver w.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  unfold finitePlaceAdicCompletionMap
  exact UniformSpace.Completion.continuous_map

/-- The canonical map on a finite-place adic completion induced by the
identity field extension is the identity map. -/
@[simp]
theorem finitePlaceAdicCompletionMap_self_apply
    (W : HeightOneSpectrum (𝓞 K))
    (x : W.adicCompletion K) :
    finitePlaceAdicCompletionMap K K W
        ⟨W, finitePlaceBelow_self W⟩ x =
      x := by
  let P : (W.valuation K).Completion → Prop := fun y =>
    finitePlaceAdicCompletionMap K K W
        ⟨W, finitePlaceBelow_self W⟩
        (id y) =
      id y
  change P x
  refine UniformSpace.Completion.induction_on
    (α := WithVal (W.valuation K)) x ?_ ?_
  · exact isClosed_eq
      ((finitePlaceAdicCompletionMap_continuous
        K K W ⟨W, finitePlaceBelow_self W⟩).comp
        ((continuous_id : Continuous (id : W.adicCompletion K → W.adicCompletion K))))
      ((continuous_id : Continuous (id : W.adicCompletion K → W.adicCompletion K)))
  · intro r
    let k : K := WithVal.equiv (W.valuation K) r
    change
      finitePlaceAdicCompletionMap K K W
          ⟨W, finitePlaceBelow_self W⟩
          (k : W.adicCompletion K) =
        (k : W.adicCompletion K)
    rw [finitePlaceAdicCompletionMap_coe
      K K W ⟨W, finitePlaceBelow_self W⟩ k]
    rfl

/-- Canonical maps between concrete adic completions compose in a
number-field tower. -/
theorem finitePlaceAdicCompletionMap_comp
    {M : Type w}
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]
    (vK : HeightOneSpectrum (𝓞 K))
    (vM : HeightOneSpectrum (𝓞 M))
    (vL : HeightOneSpectrum (𝓞 L))
    (hMK : finitePlaceBelow (K := K) vM = vK)
    (hLM : finitePlaceBelow (K := M) vL = vM)
    (hLK : finitePlaceBelow (K := K) vL = vK)
    (x : vK.adicCompletion K) :
    finitePlaceAdicCompletionMap M L vM ⟨vL, hLM⟩
        (finitePlaceAdicCompletionMap K M vK ⟨vM, hMK⟩ x) =
      finitePlaceAdicCompletionMap K L vK ⟨vL, hLK⟩ x := by
  let P : (vK.valuation K).Completion → Prop := fun y =>
    finitePlaceAdicCompletionMap M L vM ⟨vL, hLM⟩
        (finitePlaceAdicCompletionMap K M vK ⟨vM, hMK⟩
          (id y)) =
      finitePlaceAdicCompletionMap K L vK ⟨vL, hLK⟩
        (id y)
  change P x
  refine UniformSpace.Completion.induction_on
    (α := WithVal (vK.valuation K)) x ?_ ?_
  · exact isClosed_eq
      ((finitePlaceAdicCompletionMap_continuous
          M L vM ⟨vL, hLM⟩).comp
        ((finitePlaceAdicCompletionMap_continuous
            K M vK ⟨vM, hMK⟩).comp
          ((continuous_id : Continuous (id : vK.adicCompletion K → vK.adicCompletion K)))))
      ((finitePlaceAdicCompletionMap_continuous
          K L vK ⟨vL, hLK⟩).comp
        ((continuous_id : Continuous (id : vK.adicCompletion K → vK.adicCompletion K))))
  · intro r
    let k : K := WithVal.equiv (vK.valuation K) r
    change
      finitePlaceAdicCompletionMap M L vM ⟨vL, hLM⟩
          (finitePlaceAdicCompletionMap K M vK ⟨vM, hMK⟩
            (k : vK.adicCompletion K)) =
        finitePlaceAdicCompletionMap K L vK ⟨vL, hLK⟩
          (k : vK.adicCompletion K)
    rw [finitePlaceAdicCompletionMap_coe
        K M vK ⟨vM, hMK⟩ k,
      finitePlaceAdicCompletionMap_coe
        M L vM ⟨vL, hLM⟩ (algebraMap K M k),
      finitePlaceAdicCompletionMap_coe
        K L vK ⟨vL, hLK⟩ k,
      IsScalarTower.algebraMap_apply K M L]
