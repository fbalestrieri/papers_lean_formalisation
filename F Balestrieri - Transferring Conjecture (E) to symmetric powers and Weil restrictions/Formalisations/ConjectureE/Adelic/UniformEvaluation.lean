import ConjectureE.Ultra.CompletionStages
import ConjectureE.Adelic.ArithmeticPlaces

/-! # Uniform finite support for evaluation at closed points -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Adelic
open ZeroCycle Infinitesimal SheafLift
noncomputable section

set_option maxHeartbeats 990000
set_option synthInstance.maxHeartbeats 85000

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ space k) [IsProper p]

def Bad (b : Brauer.Br X) (v : Place k) : Prop :=
  ∃ x : ClosedPoint (localScheme p v),
    brauerPullback ((localScheme p v).fromSpecResidueField x.val ≫ projection v.FieldAt p) b ≠ 0

/-- All closed points at a given place are tested at once. In
particular, no bound on the degrees of the points is needed. -/
theorem finite_bad (b : Brauer.Br X) :
    {w : FinitePlace k | Bad p b (.finite w)}.Finite := by
  classical
  by_contra hc
  let S := {w : FinitePlace k | Bad p b (.finite w)}
  haveI : Infinite S := Set.infinite_coe_iff.mpr hc
  let v (i : S) : Place k := .finite i.val
  let w (i : S) := i.val.maximalIdeal
  choose x hbad using fun i : S => show Bad p b (v i) from i.property
  let K (i : S) := (localScheme p (v i)).residueField (x i).val
  let r (i : S) : (w i).adicCompletion k →+* K i := residueMap (Adelic.over p (v i)) (x i).val
  let j (i : S) := (r i).comp (algebraMap k ((w i).adicCompletion k))
  let t (i : S) : space (K i) ⟶ X :=
    (localScheme p (v i)).fromSpecResidueField (x i).val ≫ projection (v i).FieldAt p
  have ht (i : S) : t i ≫ p = spec (j i) := by
    have hr : spec (r i) = (localScheme p (v i)).fromSpecResidueField (x i).val ≫
        Adelic.over p (v i) := Spec.map_preimage _
    unfold t j
    rw [← spec_comp,hr,Category.assoc,Category.assoc]
    exact congrArg ((localScheme p (v i)).fromSpecResidueField (x i).val ≫ ·)
      (pullback.condition (f := p) (g := toBase k (v i).FieldAt))
  have hi : Function.Injective w := FinitePlace.maximalIdeal_injective.comp Subtype.val_injective
  have hint (c : k) : ∀ᶠ i in cofinite, Ultra.IntegralAt (w i) (r i) (j i c) := by
    filter_upwards [hi.tendsto_cofinite.eventually (Ultra.integral_cofinite c)] with i h
    exact ⟨_,h,rfl⟩
  obtain ⟨i,h⟩ := Ultra.exists_vanishing p j t ht (fun i => Ultra.IntegralAt (w i) (r i)) hint
    (fun i => Ultra.stages_at (w i) (r i) (residueMap_finite (Adelic.over p (v i)) (x i))) b
  exact hbad i h

/-- Uniform finite support for evaluation of cohomological Brauer
classes on any proper scheme over a number field. -/
theorem finite_evaluation : FiniteEvaluation p := by
  intro b
  apply Set.Finite.subset (((finite_bad p b).image Place.finite).union
    (Set.finite_range fun v : InfinitePlace k => Arithmetic.place (.inr v)))
  intro w hv
  cases w with
  | finite v => exact Or.inl ⟨v,hv,rfl⟩
  | real v h => exact Or.inr ⟨v,Arithmetic.place_index (.real v h)⟩
  | complex v h => exact Or.inr ⟨v,Arithmetic.place_index (.complex v h)⟩

end
end ConjectureE.Adelic
