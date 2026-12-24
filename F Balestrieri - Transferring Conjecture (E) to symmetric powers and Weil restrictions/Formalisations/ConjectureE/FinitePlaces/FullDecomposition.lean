import ConjectureE.FinitePlaces.FinitePlaceTransport
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Full decomposition group at a fixed finite place -/

open NumberField IsDedekindDomain
open scoped TensorProduct
namespace ConjectureE.FinitePlaces
noncomputable section

set_option maxHeartbeats 550000

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

variable (w : FinitePlace E) (v : FinitePlace K)

section
variable (h : Over w v)
include h

theorem local_finite : letI := overAlgebra h
    FiniteDimensional (Completion v) (Completion w) := by
  letI := overAlgebra h
  exact Module.Finite.of_surjective (projection E v ⟨w,h⟩).toLinearMap
      (projection_surjective E v ⟨w,h⟩)

theorem local_bound : letI := overAlgebra h
    Module.finrank (Completion v) (Completion w) ≤ Module.finrank K E := by
  letI := overAlgebra h
  have H := LinearMap.finrank_le_finrank_of_surjective (f := (projection E v ⟨w,h⟩).toLinearMap)
    (projection_surjective E v ⟨w,h⟩)
  rw [Module.finrank_baseChange] at H
  exact H

theorem extend_automorphism (g : Gal(E/K)) (hg : shift g w = w) :
    letI := overAlgebra h
    ∃ a : Gal(Completion w/Completion v), ∀ x,
      a (algebraMap E (Completion w) x) = algebraMap E (Completion w) (g x) := by
  letI := overAlgebra h
  letI := completionScalars h
  letI := overContinuous h
  obtain ⟨a,ha,bij,ea⟩ := through_iso g w hg
  have eq : (fun y => a (algebraMap (Completion v) (Completion w) y)) =
      algebraMap (Completion v) (Completion w) := by
    apply (v.maximalIdeal.denseRange_algebraMap K).equalizer
      (ha.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _)
    funext x
    change a (algebraMap (Completion v) (Completion w) (algebraMap K (Completion v) x)) =
      algebraMap (Completion v) (Completion w) (algebraMap K (Completion v) x)
    rw [← IsScalarTower.algebraMap_apply K (Completion v) (Completion w),
      IsScalarTower.algebraMap_apply K E (Completion w),ea,g.commutes]
  let b : Completion w →ₐ[Completion v] Completion w := ⟨a,congrFun eq⟩
  exact ⟨AlgEquiv.ofBijective b bij,ea⟩

theorem full_decomposition [IsGalois K E] (fixed : ∀ g : Gal(E/K), shift g w = w) :
    letI := overAlgebra h
    IsGalois (Completion v) (Completion w) ∧
      ∃ e : Gal(E/K) ≃ Gal(Completion w/Completion v), ∀ g x,
        (e g) (algebraMap E (Completion w) x) = algebraMap E (Completion w) (g x) := by
  letI := overAlgebra h
  letI := local_finite w v h
  choose a ha using fun g => extend_automorphism w v h g (fixed g)
  have inj : Function.Injective a := by
    intro g i e
    ext x
    apply (algebraMap E (Completion w)).injective
    rw [← ha,← ha,e]
  have low := Nat.card_le_card_of_injective a inj
  have up : Nat.card Gal(Completion w/Completion v) ≤
      Module.finrank (Completion v) (Completion w) := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  have b := local_bound w v h
  rw [← IsGalois.card_aut_eq_finrank K E] at b
  have eq := le_antisymm low (up.trans b)
  exact ⟨IsGalois.of_card_aut_eq_finrank _ _ (le_antisymm up (b.trans low)),
    Equiv.ofBijective a ((Nat.bijective_iff_injective_and_card _).mpr ⟨inj,eq⟩),ha⟩

end

end
end ConjectureE.FinitePlaces
