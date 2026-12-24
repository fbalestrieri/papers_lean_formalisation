import ConjectureE.GeometricCohomology.KummerExtension

/-! # Dimension of a prime divisor through a closed point -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Purity
open SliceTest
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace Divisor
variable {k : Type} [Field k] [CharZero k]

open ChowFiniteOrder ConjectureEGeometry.CorrespondenceCycles

/-- A prime divisor is principal in a factorial stalk at any one of
its specialisations. -/
theorem prime_at_specialization [IsIntegral Y] {x t : Y}
    [UniqueFactorizationMonoid (Y.presheaf.stalk t)]
    (hx : CodimOne x) (h : x ⤳ t) :
    ∃ (a : Y.presheaf.stalk t) (ha : Prime a), primePoint ha = x := by
  let Q := place h
  have hn : Q.asIdeal ≠ ⊥ := fun e => hx.1 ((center_place h).symm.trans
    ((center_generic Q).mpr e))
  obtain ⟨a, ha, hp⟩ := Q.isPrime.exists_mem_prime_of_ne_bot hn
  have hs : primePoint hp ⤳ center t Q :=
    (center_le _ _).mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr ha)
  rw [show center t Q = x from center_place h] at hs
  exact ⟨a, hp, (hx.2 _ hs).resolve_left (prime_codim hp).1⟩

/-- A principal divisor in the stalk embeds topologically in every
closed subset containing its generic point. -/
theorem lower_at_prime {Z : Set Y} (hZ : IsClosed Z) (t : Y)
    [IsNoetherianRing (Y.presheaf.stalk t)]
    {a : Y.presheaf.stalk t} (ha : Prime a) (hz : primePoint ha ∈ Z) :
    ringKrullDim (Y.presheaf.stalk t) ≤ topologicalKrullDim Z + 1 := by
  let A := Y.presheaf.stalk t
  let I := Ideal.span {a}
  let i := spec (Ideal.Quotient.mk I)
  haveI : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _
    Ideal.Quotient.mk_surjective
  let j := Y.fromSpecStalk t
  have h : ∀ z : space (A ⧸ I), (i ≫ j) z ∈ Z := by
    intro z
    have e : primePoint ha ⤳ center t (i z) := by
      apply (center_le _ _).mpr
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      change Ideal.Quotient.mk I a ∈ z.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a))]
      exact z.asIdeal.zero_mem
    exact e.mem_closed hZ hz
  have hdim : ringKrullDim (A ⧸ I) ≤ topologicalKrullDim Z := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact IsInducing.topologicalKrullDim_le
      ((j.isEmbedding.isInducing.comp i.isClosedEmbedding.isInducing).codRestrict h)
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact (Ideal.height_le_ringKrullDim_quotient_add_one
    (show a ∈ IsLocalRing.maximalIdeal A from ha.not_unit)).trans
      (add_le_add_left hdim 1)

/-- The dimension estimate for closed subsets containing a prime
divisor, proved locally at a closed point. -/
theorem codimension_one [IsIntegral Y] [NoetherianSpace Y] (p : Y ⟶ space k) [Smooth p]
    {Z : Set Y} (hZ : IsClosed Z) {x : Y} (hx : CodimOne x) (hz : x ∈ Z) :
    topologicalKrullDim Y ≤ topologicalKrullDim Z + 1 := by
  obtain ⟨t, ht, hc⟩ := (isClosed_closure (s := ({x} : Set Y))).exists_closed_singleton
    ⟨x, subset_closure (Set.mem_singleton x)⟩
  haveI := Projection.factorial_stalk p t
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨a, ha, he⟩ := prime_at_specialization hx (specializes_iff_mem_closure.mpr ht)
  rw [← closedPoint_coheight p t hc, ← ringKrullDim_stalk_eq_coheight]
  exact lower_at_prime hZ t ha (he.symm ▸ hz)

end
end ConjectureE.SheafLift.Purity
