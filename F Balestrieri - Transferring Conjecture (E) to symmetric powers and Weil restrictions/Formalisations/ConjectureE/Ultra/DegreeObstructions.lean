import ConjectureE.Ultra.ValuedData
import ConjectureE.Core.PointCharacters
import ConjectureE.Core.PrimeDegree

/-! # Valued fields witnessing a failure of the prime degree comparison at infinitely many places -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ZeroCycle Adelic
noncomputable section

set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 115000

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} (p : X ⟶ space k) [IsProper p]
    {l : ℕ}

structure Obstruction (l : ℕ) where
  L : Type
  [field : Field L]
  [alg : Algebra k L]
  data : ValuedData L
  d : CH0.Distinct (structureMap L p) l

attribute [instance] Obstruction.field Obstruction.alg

theorem obstruction_at (hl : Nat.Prime l) (v : FinitePlace k) (hv : BadNorm p l (.finite v)) :
    ∃ B : Obstruction p l, ∀ c : k,
      IntegralConstant v.maximalIdeal c →
        B.data.Contains (algebraMap k B.L c) := by
  let w : Place k := .finite v
  let F := w.FieldAt
  letI : Field F := w.fieldAt
  letI : Algebra k F := w.algebraAt
  obtain ⟨L,_,_,hf,_,_,⟨d⟩⟩ := CH0.distinct_extension p F hl hv
  obtain ⟨D,hD⟩ := data_at v.maximalIdeal L (algebraMap F L) (RingHom.finite_algebraMap.mpr hf)
  refine ⟨{L := L,data := D,d := d},fun c hc => ?_⟩
  change D.Contains (algebraMap k L c)
  rw [IsScalarTower.algebraMap_apply k F L]
  exact hD _ hc

theorem obstruction_sequence (h : Variety p) (hl : Nat.Prime l) (bad : ¬DegreeOutside p l) :
    ∃ B : ℕ → Obstruction p l, ∀ c : k, ∀ᶠ i in atTop,
      (B i).data.Contains (algebraMap k (B i).L c) := by
  classical
  let S := {v : FinitePlace k | BadNorm p l (.finite v)}
  haveI : Infinite S := by
    apply Set.infinite_coe_iff.mpr
    intro hs
    apply bad
    apply (outside_iff_norms p h).mpr
    apply Set.Finite.subset ((hs.image Place.finite).union
      (Set.finite_range fun v : InfinitePlace k => Arithmetic.place (.inr v)))
    intro w hw
    cases w with
    | finite v => exact Or.inl ⟨v,hw,rfl⟩
    | real v h => exact Or.inr ⟨v,Arithmetic.place_index (.real v h)⟩
    | complex v h => exact Or.inr ⟨v,Arithmetic.place_index (.complex v h)⟩
  let e := Infinite.natEmbedding S
  choose B hB using fun i => obstruction_at p hl (e i).val (e i).property
  have hi : Function.Injective (fun i => (e i).val.maximalIdeal) :=
    FinitePlace.maximalIdeal_injective.comp (Subtype.val_injective.comp e.injective)
  refine ⟨B,fun c => ?_⟩
  have hc := hi.tendsto_cofinite.eventually (integral_constants c)
  rw [Nat.cofinite_eq_atTop] at hc
  exact hc.mono fun i h => hB i c h

end
end ConjectureE.Ultra
