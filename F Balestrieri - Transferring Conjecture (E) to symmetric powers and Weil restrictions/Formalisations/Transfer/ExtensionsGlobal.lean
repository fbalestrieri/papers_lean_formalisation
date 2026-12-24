import Transfer.ExtensionsAuxiliary
import Transfer.ExtensionsPolynomial

/-! # Simultaneous approximation with disjointness

The local input is a nonempty open set of monic polynomials presenting
each algebra. The auxiliary place for irreducibility is chosen separately.
-/

open NumberField Polynomial
open scoped TensorProduct ConjectureE.LocalApproximation
namespace ConjectureE.Transfer
open LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {F : Type} [Field F] [NumberField F] {d : ℕ}
    (M : Type) [Field M] [NumberField M] [Algebra F M]
    (S : Set (Place F)) (hS : S.Finite) (hd : 0 < d)

include hS hd in
/-- Weak approximation with an unconditional irreducibility constraint
over an arbitrary prescribed extension of the base number field. -/
theorem approximate_irreducible (U : ∀ v : S, Set (Fin d → v.val.FieldAt))
    (op : ∀ v, IsOpen (U v)) (ne : ∀ v, (U v).Nonempty) :
    ∃ a : Fin d → F, Irreducible ((monicForm a).map (algebraMap F M)) ∧
      ∀ v : S, (fun i => algebraMap F v.val.FieldAt (a i)) ∈ U v := by
  classical
  obtain ⟨v,W,hv,ow,nw,hw⟩ := auxiliary_open M S hS hd
  let T := insert v S
  let V (w : T) : Set (Fin d → w.val.FieldAt) :=
    if h : w.val ∈ S then U ⟨w.val,h⟩
    else if e : w.val = v then e.symm ▸ W else Set.univ
  have H (w : T) : IsOpen (V w) ∧ (V w).Nonempty := by
    rcases w with ⟨w, hw'⟩
    rcases hw' with rfl | h
    · simpa only [V,dif_neg hv,dif_pos rfl] using And.intro ow nw
    · simpa only [V,dif_pos h] using And.intro (op ⟨w,h⟩) (ne ⟨w,h⟩)
  obtain ⟨a,ha⟩ := approximate_coefficients T (hS.insert v) V
    (fun w => (H w).1) (fun w => (H w).2)
  refine ⟨a,hw a ?_,fun w => ?_⟩
  · simpa only [V,dif_neg hv,dif_pos rfl] using ha ⟨v,.inl rfl⟩
  · simpa only [V,dif_pos w.property] using ha ⟨w.val,.inr w.property⟩

/-- A nonempty open family of degree-`d` equations for a given local
algebra. This is purely local and involves no number fields. -/
def OpenPresentation (d : ℕ) (E : Type) [NormedField E]
    (A : Type) [CommRing A] [Algebra E A] : Prop :=
  ∃ U : Set (Fin d → E), IsOpen U ∧ U.Nonempty ∧
    ∀ a ∈ U, Nonempty (AdjoinRoot (monicForm a) ≃ₐ[E] A)

include hS hd in
/-- Globalisation in Propositions 3.2 and 3.4, given local open
presentations. In particular there is no compatibility hypothesis on the
chosen presentations at different places. -/
theorem field_of_open_presentations (A : S → Type)
    [∀ v, CommRing (A v)] [∀ v, Algebra v.val.FieldAt (A v)]
    (hA : ∀ v : S, OpenPresentation d v.val.FieldAt (A v)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L),
      Module.finrank F L = d ∧ IsField (M ⊗[F] L) ∧
        ∀ v : S, Nonempty (v.val.FieldAt ⊗[F] L ≃ₐ[v.val.FieldAt] A v) := by
  choose U op ne h using hA
  obtain ⟨a,hirr,ha⟩ := approximate_irreducible M S hS hd U op ne
  rw [← form_degree a]
  refine field_of_polynomial M (fun v : S => v.val.FieldAt) A (form_monic a) hirr ?_
  intro v
  rw [form_map]
  exact h v _ (ha v)

end
end ConjectureE.Transfer
