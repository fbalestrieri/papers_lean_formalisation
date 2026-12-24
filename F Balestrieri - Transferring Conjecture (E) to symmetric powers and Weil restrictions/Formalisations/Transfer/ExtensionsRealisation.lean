import Transfer.ExtensionsPrescribed
import Transfer.ExtensionsCycles

/-! # Realising finitely many effective zero-cycles by one field extension

The arithmetic step in both Propositions 3.2 and 3.4 applies to arbitrary
finite sets of places, arbitrary auxiliary number fields and positive degree.
-/

open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of F)) [IsProper p]

/-- The extension realising the residue algebras of all prescribed cycles,
with one factor for each unit of multiplicity. -/
theorem realise_effective_cycles (M : Type) [Field M] [NumberField M] [Algebra F M]
    (T : Set (Place F)) (hT : T.Finite) {r : ℕ} (hr : 0 < r)
    (c : ∀ v, ZeroCycle (localScheme p v))
    (hc : ∀ v ∈ T, c v ∈ effective _ ∧ degree (Adelic.over p v) (c v) = (r : ℤ)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L),
      Module.finrank F L = r ∧ IsField (M ⊗[F] L) ∧ ∀ v ∈ T,
        Nonempty (v.FieldAt ⊗[F] L ≃ₐ[v.FieldAt] residueProduct (Adelic.over p v) (c v)) := by
  let I (v : T) := Disc.Index (c v.val)
  let E (v : T) (i : I v) := Disc.Residue (Adelic.over p v.val) i.1.val
  have he (v : T) : Module.finrank v.val.FieldAt (∀ i, E v i) = r :=
    Int.ofNat_injective ((residueProduct_degree (Adelic.over p v.val)
      (hc v.val v.property).1).trans (hc v.val v.property).2)
  obtain ⟨L,hL,hN,hA,hdeg,hdis,h⟩ := prescribed_local_products M T hT hr I E he
  exact ⟨L,hL,hN,hA,hdeg,hdis,fun v hv => h ⟨v,hv⟩⟩

end
end ConjectureE.Transfer
