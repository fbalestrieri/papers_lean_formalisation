import Transfer.Preparation
import Transfer.ExtensionsRealisation

/-! # The common field and prescribed local algebras in Proposition 3.2 -/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000

variable {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of F)) [IsProper p]

/-- One field L linearly disjoint from M realises all prescribed residue algebras.
For each tested Brauer class the sum of local invariants over T vanishes. -/
theorem realise_orthogonal_cycles (hp : Variety p)
    (M : Type) [Field M] [NumberField M] [Algebra F M]
    (S : Set (Place F)) (hS : S.Finite)
    {d : ℤ} {z : ∀ v, ZeroCycle (localScheme p v)} (hz : OrthogonalCycles p d z)
    (y : ClosedPoint Y) (A : Set (Br Y)) (hA : A.Finite) (N : ℕ+)
    (kill : ∀ b ∈ A, N.val • b = 0) (lower : ℕ) :
    ∃ (T : Finset (Place F)) (q : ℕ) (c : ∀ v, ZeroCycle (localScheme p v))
      (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L),
      S ⊆ T ∧ GoodOutside p T A ∧ N.val ∣ q ∧ lower < Module.finrank F L ∧
      (Module.finrank F L : ℤ) = d + q * degree p (point y) ∧ IsField (M ⊗[F] L) ∧
      (∀ v ∈ T, c v ∈ effective _ ∧ degree (Adelic.over p v) (c v) = (Module.finrank F L : ℤ) ∧
        (∃ w, c v - z v = N.val • w) ∧
        Nonempty (v.FieldAt ⊗[F] L ≃ₐ[v.FieldAt] residueProduct (Adelic.over p v) (c v))) ∧
      (∀ b ∈ A, localSum p T c b = 0) := by
  obtain ⟨T,q,r,c,hsub,hgood,hq,hr,he,hc,hsum⟩ :=
    prepare_cycles p hp S hS hz y A hA N kill lower
  obtain ⟨L,hL,hNF,hA',hdeg,hdis,halg⟩ := realise_effective_cycles p M T T.finite_toSet
    (Nat.zero_le lower |>.trans_lt hr) c (fun v hv => ⟨(hc v hv).1,(hc v hv).2.1⟩)
  subst r
  exact ⟨T,q,c,L,hL,hNF,hA',hsub,hgood,hq,hr,he,hdis,
    fun v hv => ⟨(hc v hv).1,(hc v hv).2.1,(hc v hv).2.2,halg v hv⟩,hsum⟩

end
end ConjectureE.Transfer
