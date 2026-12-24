import Transfer.CompletionFactorsFinite
import Transfer.CompletionFactorsInfinite

/-! # All local fields of an extension, indexed by tensor factors

The equivalence preserves the place below and identifies the chosen
L-algebras. Transport of a Brauer class through the field isomorphism
has the invariant of its corestriction to the lower completion.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ZeroCycles.Localization
namespace ConjectureE.Transfer.CompletionFactors
open Adelic.Arithmetic Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

attribute [local instance] Weil.rightFactor

variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

def identify : ∀ v : Place F, Identification L v
  | .finite u => finiteIdentification L u
  | .real u h => realIdentification L u h
  | .complex u h => complexIdentification L u h

abbrev Index := Σ v : Place F, Factor F v.FieldAt L

def locations (j : Index F L) : Place L := (identify F L j.1).loc j.2

theorem locations_bijective : Function.Bijective (locations F L) := by
  constructor
  · rintro ⟨v,i⟩ ⟨w,j⟩ h
    have e : v = w := ((identify F L v).liesOver i).symm.trans
      ((congrArg (below F) h).trans ((identify F L w).liesOver j))
    subst w
    exact congrArg (Sigma.mk v) ((identify F L v).inj h)
  · intro w
    obtain ⟨j,hj⟩ := (identify F L (below F w)).cover w rfl
    exact ⟨⟨_,j⟩,hj⟩

/-- All places of L, including complex places over a real base place. -/
def places : Index F L ≃ Place L := Equiv.ofBijective _ (locations_bijective F L)

variable {F} (v : Place F) (j : Factor F v.FieldAt L)

theorem places_below : below F (places F L ⟨v,j⟩) = v :=
  (identify F L v).liesOver j

def fieldEquiv : FactorField F v.FieldAt L j ≃ₐ[L] (places F L ⟨v,j⟩).FieldAt :=
  ((identify F L v).compatible j).choose

/-- Continuity of the canonical map from the lower completion to the
upper completion, including the possible conjugation at infinity. -/
theorem continuous_fieldEquiv :
    @Continuous _ _ (fieldTopology v) (fieldTopology (places F L ⟨v,j⟩))
      (fun a : v.FieldAt => fieldEquiv L v j (algebraMap v.FieldAt (FactorField F v.FieldAt L j) a)) :=
  ((identify F L v).compatible j).choose_spec.1

theorem invariant (b : FieldBr (FactorField F v.FieldAt L j)) :
    canonical F v (corestrict (K := v.FieldAt) b) =
      canonical L (places F L ⟨v,j⟩) (brauerPullback
        (Spec.map (CommRingCat.ofHom (fieldEquiv L v j).toRingEquiv.toRingHom)) b) :=
  ((identify F L v).compatible j).choose_spec.2 b

/-- The places of the extension above a finite set are finite. -/
theorem finite_preimage (S : Set (Place F)) (hS : S.Finite) :
    (below F ⁻¹' S : Set (Place L)).Finite := by
  haveI := hS.to_subtype
  let f (z : Σ u : S, Factor F u.val.FieldAt L) := places F L ⟨z.1.val,z.2⟩
  apply (Set.finite_range f).subset
  intro w hw
  obtain ⟨⟨t,i⟩,rfl⟩ := (places F L).surjective w
  exact ⟨⟨⟨t,places_below L t i ▸ (show below F _ ∈ S from hw)⟩,i⟩,rfl⟩

end
end ConjectureE.Transfer.CompletionFactors
