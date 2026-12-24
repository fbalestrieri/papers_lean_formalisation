import Transfer.Realisation
import Transfer.ExtensionsCompletions

/-! # The sum of local corestrictions in Proposition 3.2(ii)

We work with the canonical field factors of F_v ⊗ L. This avoids
choosing embeddings of the archimedean completions at this stage.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.BrauerFibreTrace
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic
open ConjectureEGeometry.ZeroCycles.Localization
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000

variable {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of F)) [IsProper p] (L : Type) [Field L] [NumberField L] [Algebra F L]

abbrev FactorPoints (v : Place F) :=
  ∀ j : Factor F v.FieldAt L,
    RationalPoint (structureMap (FactorField F v.FieldAt L j) (Adelic.over p v))

/-- The cycle of an entire tuple of points above v, with multiplicity. -/
def factorCycle (v : Place F) (x : FactorPoints p L v) : ZeroCycle (localScheme p v) :=
  ∑ j : Factor F v.FieldAt L, ZeroCycle.norm (FactorField F v.FieldAt L j)
    (Adelic.over p v) (sectionCycle _ (x j).val (x j).property)

/-- The invariant of the sum of the corestrictions at one base place. -/
def factorPairing (v : Place F) (x : FactorPoints p L v) (b : Br Y) : QModZ :=
  canonical F v (∑ j : Factor F v.FieldAt L,
    fieldTransfer (algebraMap v.FieldAt (FactorField F v.FieldAt L j))
      (RingHom.finite_algebraMap.mpr inferInstance)
      (brauerPullback ((x j).val ≫ projection (FactorField F v.FieldAt L j) (Adelic.over p v))
        (brauerPullback (projection v.FieldAt p) b)))

theorem factorPairing_eq (v : Place F) (x : FactorPoints p L v) (b : Br Y) :
    factorPairing p L v x b =
      canonical F v (eval (Adelic.over p v) (factorCycle p L v x)
        (brauerPullback (projection v.FieldAt p) b)) :=
  congrArg (canonical F v) (sum_corestrictions (Adelic.over p v)
    (FactorField F v.FieldAt L) x rfl _)

omit [IsProper p] in
theorem factorPairing_zero {T : Finset (Place F)} {A : Set (Br Y)}
    (good : GoodOutside p T A) {v : Place F} (hv : v ∉ T)
    (x : FactorPoints p L v) {b : Br Y} (hb : b ∈ A) :
    factorPairing p L v x b = 0 := by
  unfold factorPairing
  rw [← map_zero (canonical F v)]
  apply congrArg
  apply Finset.sum_eq_zero
  intro j _
  let E := FactorField F v.FieldAt L j
  let a := (x j).val ≫ projection E (Adelic.over p v)
  have ha : a ≫ Adelic.over p v = toBase v.FieldAt E := by
    unfold a
    rw [Category.assoc,show projection E (Adelic.over p v) ≫ Adelic.over p v =
      structureMap E (Adelic.over p v) ≫ toBase v.FieldAt E from pullback.condition,
      ← Category.assoc,(x j).property,Category.id_comp]
  have e := (good v hv).2.2 b hb E a ha
  rw [brauerPullback_comp a _,AddMonoidHom.comp_apply] at e
  rw [e,map_zero]

/-- Points over every tensor factor, and exact vanishing of the global
sum of invariants of corestrictions for every prescribed Brauer class. -/
theorem factor_points_orthogonal {T : Finset (Place F)} {A : Set (Br Y)}
    (good : GoodOutside p T A) (c : ∀ v, ZeroCycle (localScheme p v))
    (hc : ∀ v ∈ T, c v ∈ effective _ ∧
        Nonempty (v.FieldAt ⊗[F] L ≃ₐ[v.FieldAt] residueProduct (Adelic.over p v) (c v)))
    (hs : ∀ b ∈ A, localSum p T c b = 0) :
    ∃ x : ∀ v, FactorPoints p L v, (∀ v ∈ T, factorCycle p L v (x v) = c v) ∧
      ∀ b ∈ A, ∑ᶠ v, factorPairing p L v (x v) b = 0 := by
  classical
  have H (v : Place F) : ∃ t : FactorPoints p L v, v ∈ T → factorCycle p L v t = c v := by
    by_cases h : v ∈ T
    · obtain ⟨x,hx⟩ := recover_factor_cycle p L v (hc v h).1 (hc v h).2
      exact ⟨x,fun _ => hx⟩
    obtain ⟨y⟩ := (good v h).2.1
    exact ⟨fun j => RationalPoint.extend _ _ y,fun h' => (h h').elim⟩
  choose x hx using H
  refine ⟨x,hx,fun b hb => ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := T)]
  · refine Eq.trans ?_ (hs b hb)
    apply Finset.sum_congr rfl
    intro v hv
    rw [factorPairing_eq,hx v hv]
  intro v hv
  by_contra h
  exact hv (factorPairing_zero p L good h (x v) hb)

/-- Proposition 3.2 at the level of tensor factors and any prescribed
finite collection of tests. The conclusion includes a point on every
factor, even away from the finite set of prescribed cycles. -/
theorem proposition_3_2_tensor (hp : Variety p)
    (M : Type) [Field M] [NumberField M] [Algebra F M]
    (S : Set (Place F)) (hS : S.Finite)
    {d : ℤ} {z : ∀ v, ZeroCycle (localScheme p v)} (hz : OrthogonalCycles p d z)
    (y : ClosedPoint Y) (A : Set (Br Y)) (hA : A.Finite) (N : ℕ+)
    (kill : ∀ b ∈ A, N.val • b = 0) :
    ∃ (T : Finset (Place F)) (q : ℕ) (L : Type)
      (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (x : ∀ v, FactorPoints p L v),
      S ⊆ T ∧ GoodOutside p T A ∧ N.val ∣ q ∧
      (Module.finrank F L : ℤ) = d + q * degree p (point y) ∧ IsField (M ⊗[F] L) ∧
      (∀ v ∈ T, factorCycle p L v (x v) ∈ effective _ ∧
        degree (Adelic.over p v) (factorCycle p L v (x v)) = (Module.finrank F L : ℤ) ∧
        ∃ w, factorCycle p L v (x v) - z v = N.val • w) ∧
      ∀ b ∈ A, ∑ᶠ v, factorPairing p L v (x v) b = 0 := by
  obtain ⟨T,q,c,L',hL,hNF,hA',hsub,hgood,hq,_,he,hdis,hc,hsum⟩ :=
    realise_orthogonal_cycles p hp M S hS hz y A hA N kill 0
  obtain ⟨x,hx,hxs⟩ := factor_points_orthogonal p L' hgood c
    (fun v hv => ⟨(hc v hv).1,(hc v hv).2.2.2⟩) hsum
  refine ⟨T,q,L',hL,hNF,hA',x,hsub,hgood,hq,he,hdis,?_,hxs⟩
  intro v hv
  rw [hx v hv]
  exact ⟨(hc v hv).1,(hc v hv).2.1,(hc v hv).2.2.1⟩

end
end ConjectureE.Transfer
