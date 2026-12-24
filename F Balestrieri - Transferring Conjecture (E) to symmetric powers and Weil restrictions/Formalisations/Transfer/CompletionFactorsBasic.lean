import Transfer.CompletionFactorsFields
import Transfer.CompletionFactorsInvariant

/-! # Indexing completions by the factors of a tensor product -/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ZeroCycles.Localization
namespace ConjectureE.Transfer.CompletionFactors
open Adelic.Arithmetic Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

/-- The actual topology of the chosen completion. -/
abbrev fieldTopology : (v : Place F) → TopologicalSpace v.FieldAt
  | .finite u => inferInstanceAs (TopologicalSpace (FinitePlaces.Completion u))
  | .real _ _ => inferInstanceAs (TopologicalSpace ℝ)
  | .complex _ _ => inferInstanceAs (TopologicalSpace ℂ)

def infinite (v : InfinitePlace F) : Place F := Adelic.Arithmetic.place (.inr v)

theorem infinite_real {v : InfinitePlace F} (h : v.IsReal) : infinite v = .real v h := by
  classical
  simp [infinite,Adelic.Arithmetic.place,h]

theorem infinite_complex {v : InfinitePlace F} (h : v.IsComplex) : infinite v = .complex v h := by
  classical
  simp [infinite,Adelic.Arithmetic.place,InfinitePlace.not_isReal_iff_isComplex.mpr h]

theorem infinite_injective : Function.Injective (infinite (F := F)) := by
  intro u v he
  exact Sum.inr.inj ((index_place (.inr u)).symm.trans
    ((congrArg index he).trans (index_place (.inr v))))

theorem infinite_ne_finite (u : InfinitePlace F) (v : FinitePlace F) :
    infinite u ≠ Place.finite v := by
  intro h
  have he : Sum.inr u = index (.finite v) := (index_place (.inr u)).symm.trans (congrArg index h)
  cases he

variable [Algebra F L]

def below (F : Type) [Field F] [NumberField F] [Algebra F L] : Place L → Place F
  | .finite u => .finite (FinitePlaces.below F u)
  | .real w _ | .complex w _ => infinite (w.comap (algebraMap F L))

theorem below_infinite (w : InfinitePlace L) :
    below F (infinite w) = infinite (w.comap (algebraMap F L)) := by
  rcases w.isReal_or_isComplex with h | h
  · rw [infinite_real h]; rfl
  · rw [infinite_complex h]; rfl

theorem finite_above {v : FinitePlace F} {w : Place L} (h : below F w = .finite v) :
    ∃ u : FinitePlaces.Above L v, Place.finite u.val = w := by
  cases w with
  | finite u => exact ⟨⟨u,(FinitePlaces.over_iff u v).mpr (Place.finite.inj h)⟩,rfl⟩
  | real w _ | complex w _ => exact (infinite_ne_finite _ v h).elim

theorem infinite_above {v : InfinitePlace F} {w : Place L} (h : below F w = infinite v) :
    ∃ u : InfinitePlace L, u.comap (algebraMap F L) = v ∧ infinite u = w := by
  cases w with
  | finite u => exact (infinite_ne_finite v _ h.symm).elim
  | real w hw => exact ⟨w,infinite_injective h,infinite_real hw⟩
  | complex w hw => exact ⟨w,infinite_injective h,infinite_complex hw⟩

attribute [local instance] Weil.rightFactor

variable (L) (v : Place F)
local notation "J" => Factor F v.FieldAt L
local notation "E" => FactorField F v.FieldAt L

/-- The factor indexed by j really is the named completion over L.
The induced homomorphism of completions is continuous, and transfer
to the lower completion computes the invariant. -/
def Compatible (j : J) (w : Place L) : Prop :=
  ∃ e : E j ≃ₐ[L] w.FieldAt,
    @Continuous _ _ (fieldTopology v) (fieldTopology w)
      (fun a : v.FieldAt => e (algebraMap v.FieldAt (E j) a)) ∧
    ∀ b : FieldBr (E j),
    canonical F v (corestrict (K := v.FieldAt) b) =
      canonical L w (brauerPullback (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)) b)

structure Identification where
  loc : J → Place L
  inj : Function.Injective loc
  liesOver : ∀ j, below F (loc j) = v
  cover : ∀ w : Place L, below F w = v → ∃ j, loc j = w
  compatible : ∀ j, Compatible L v j (loc j)

end
end ConjectureE.Transfer.CompletionFactors
