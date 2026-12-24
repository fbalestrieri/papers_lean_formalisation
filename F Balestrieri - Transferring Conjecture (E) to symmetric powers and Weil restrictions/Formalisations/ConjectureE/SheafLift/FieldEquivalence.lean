import ConjectureE.Adelic.ArithmeticSequence

/-! # The field comparison is an isomorphism -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

namespace FieldCohomology
open ClassFieldTheory.Brauer
variable {k : Type} [Field k]

/-- Inflation and the étale comparison can both be computed at a common
finite Galois stage. Faithfulness of inflation gives uniqueness on the left. -/
theorem Related.left {a a' : Brauer (space k)} {b : Br k}
    (h : Related a b) (h' : Related a' b) : a = a' := by
  obtain ⟨E,x,rfl,rfl⟩ := h
  obtain ⟨F,y,rfl,hy⟩ := h'
  obtain ⟨T,u,v,hx,hu,hv,he⟩ := common x y
  rw [← hu,← he,finiteInflation_injective T (hx.trans (hy.symm.trans hv.symm))]

theorem toContinuous_injective (k : Type) [Field k] [CharZero k] :
    Function.Injective (toContinuous k) := by
  intro a b e
  have h : Related a (toContinuous k a) := (related_exists a).choose_spec
  rw [e] at h
  exact h.left (related_exists b).choose_spec

/-- The torsion subgroup of the second étale cohomology of a field in
characteristic zero identifies with continuous Galois cohomology. -/
def continuousEquiv (k : Type) [Field k] [CharZero k] : Brauer (space k) ≃+ Br k :=
  AddEquiv.ofBijective (toContinuous k)
    ⟨toContinuous_injective k,toContinuous_surjective k⟩

theorem continuousEquiv_natural {l : Type} [Field l] [CharZero k] [CharZero l]
    (f : k →+* l) (x : Brauer (space k)) :
    continuousEquiv l (brauerPullback (spec f) x) =
      ClassFieldTheory.Brauer.restrict f (continuousEquiv k x) :=
  toContinuous_natural f x

end FieldCohomology

end
end ConjectureE.SheafLift

namespace ConjectureE.Adelic.Arithmetic
open Lifting SheafLift.FieldCohomology ClassFieldTheory.Brauer
noncomputable section

variable {k : Type} [Field k] [NumberField k]

/-- Comparison with the continuous cohomology of each completion, using
the chosen real or complex embedding at an infinite place. -/
def localEquiv (v : ConjectureE.Place k) :
    Brauer.FieldBr v.FieldAt ≃+ LocalBr (index v) :=
  (continuousEquiv v.FieldAt).trans (restrictEquiv (identify v).symm)

theorem atPlace_bijective (v : ConjectureE.Place k) :
    Function.Bijective (atPlace v) := (localEquiv v).bijective

theorem invariants_injective (I : ∀ w : Index k, LocalBr w →+ QModZ)
    (sep : ∀ w, Function.Injective (I w)) (v : ConjectureE.Place k) :
    Function.Injective (invariants I v) :=
  (sep _).comp (atPlace_bijective v).injective

end
end ConjectureE.Adelic.Arithmetic
