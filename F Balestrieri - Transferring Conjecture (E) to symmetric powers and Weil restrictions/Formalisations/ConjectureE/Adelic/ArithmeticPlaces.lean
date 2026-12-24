import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.DirectSum
import ConjectureE.SheafLift.ContinuousLevels

/-! # Transport of local Brauer groups through the named completions -/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ConjectureEGeometry.EtaleBrauer
open ClassFieldTheory.Brauer hiding Place
namespace ConjectureE.Adelic
open ZeroCycle Lifting SheafLift SheafLift.FieldCohomology
noncomputable section

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Arithmetic
variable {k : Type} [Field k] [NumberField k]

abbrev Index (k : Type) [Field k] [NumberField k] :=
  HeightOneSpectrum (𝓞 k) ⊕ InfinitePlace k

def index : Place k → Index k
  | .finite w => .inl w.maximalIdeal
  | .real w _ => .inr w
  | .complex w _ => .inr w

open scoped Classical in
def place : Index k → Place k
  | .inl w => .finite (.mk w)
  | .inr w => if h : w.IsReal then .real w h
    else .complex w (InfinitePlace.not_isReal_iff_isComplex.mp h)

theorem index_place (w : Index k) : index (place w) = w := by
  classical
  cases w with
  | inl v => exact congrArg Sum.inl (FinitePlace.maximalIdeal_mk v)
  | inr v => by_cases h : v.IsReal <;> simp [place,index,h]

theorem place_index (v : Place k) : place (index v) = v := by
  classical
  cases v with
  | finite v => exact congrArg Place.finite (FinitePlace.mk_maximalIdeal v)
  | real v h => simp [index,place,h]
  | complex v h => simp [index,place,InfinitePlace.not_isReal_iff_isComplex.mpr h]

def indexEquiv (k : Type) [Field k] [NumberField k] : Place k ≃ Index k :=
  ⟨index,place,place_index,index_place⟩

abbrev Completion (w : Index k) := placeCompletion k w

def inclusion : ∀ w : Index k, k →+* Completion w
  | .inl w => algebraMap k (w.adicCompletion k)
  | .inr w => algebraMap k w.Completion

def identify : ∀ v : Place k, Completion (index v) ≃+* v.FieldAt
  | .finite w => RingEquiv.refl (w.maximalIdeal.adicCompletion k)
  | .real _ h => InfinitePlace.Completion.ringEquivRealOfIsReal h
  | .complex _ h => InfinitePlace.Completion.ringEquivComplexOfIsComplex h

theorem identify_inclusion (v : Place k) (t : k) :
    identify v (inclusion (index v) t) = algebraMap k v.FieldAt t := by
  cases v with
  | finite v => rfl
  | real v h =>
    exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe h
      ((WithAbs.equiv v.val).symm t)
  | complex v h =>
    exact InfinitePlace.Completion.extensionEmbedding_coe v
      ((WithAbs.equiv v.val).symm t)

/-- Change from the named local field to the arithmetic completion. -/
def atPlace (v : Place k) : Brauer.FieldBr v.FieldAt →+ ClassFieldTheory.Brauer.Br (Completion (index v)) :=
  (restrictEquiv (identify v).symm).toAddMonoidHom.comp (toContinuous v.FieldAt)

theorem atPlace_pull (v : Place k) (a : Brauer.FieldBr k) :
    atPlace v (brauerPullback (toBase k v.FieldAt) a) =
      ClassFieldTheory.Brauer.restrict (inclusion (index v)) (toContinuous k a) := by
  have E : (identify v).symm.toRingHom.comp (algebraMap k v.FieldAt) = inclusion (index v) := by
    ext x
    exact (identify v).symm_apply_eq.mpr (identify_inclusion v x).symm
  change ClassFieldTheory.Brauer.restrict (identify v).symm.toRingHom
    (toContinuous v.FieldAt (brauerPullback (toBase k v.FieldAt) a)) = _
  rw [show toContinuous v.FieldAt (brauerPullback (toBase k v.FieldAt) a) =
    ClassFieldTheory.Brauer.restrict (algebraMap k v.FieldAt) (toContinuous k a) from
      toContinuous_natural (algebraMap k v.FieldAt) a]
  rw [← AddMonoidHom.comp_apply,restrict_comp,E]

end Arithmetic
end
end ConjectureE.Adelic
