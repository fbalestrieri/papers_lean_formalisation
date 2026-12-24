import Transfer.CompletionFactors
import Transfer.WeilBaseTensor

/-! # The tensor decomposition indexed by all places above a place

The index set is the actual fibre of the restriction map on places.
The map from the lower completion to each upper completion is continuous
and extends the given homomorphism of number fields. The resulting
decomposition can be used directly in Lemma 4.1(iv).
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ZeroCycles.Localization
open scoped TensorProduct
namespace ConjectureE.Transfer.CompletionFactors
open Adelic.Arithmetic Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000
set_option maxRecDepth 3500

attribute [local instance] Weil.rightFactor Weil.factorCharZero Pushdown.rightScalars

variable {F : Type} [Field F] [NumberField F]
    (L : Type) [Field L] [NumberField L] [Algebra F L] (v : Place F)

abbrev Above := {w : Place L // below F w = v}

local notation "J" => Factor F v.FieldAt L
local notation "B" => FactorField F v.FieldAt L

/-- Place indexing restricted to the fibre over v. -/
def fibre : J ≃ Above L v := Equiv.ofBijective
  (fun j => ⟨places F L ⟨v,j⟩,places_below L v j⟩) (by
    constructor
    · intro i j h
      exact (identify F L v).inj (congrArg Subtype.val h)
    · intro w
      obtain ⟨j,hj⟩ := (identify F L v).cover w.val w.property
      exact ⟨j,Subtype.ext hj⟩)

abbrev fibreFinite : Fintype (Above L v) := Fintype.ofEquiv _ (fibre L v)

variable (w : Above L v)
local notation "i" => Equiv.symm (fibre L v) w

private def move {u t : Place L} (h : u = t) : u.FieldAt ≃ₐ[L] t.FieldAt :=
  h ▸ AlgEquiv.refl

private theorem named : places F L ⟨v,i⟩ = w.val :=
  congrArg Subtype.val ((fibre L v).apply_symm_apply w)

def namedEquiv : B i ≃ₐ[L] w.val.FieldAt :=
  (fieldEquiv L v i).trans (move L (named L v w))

/-- The extension of the completion of F into the completion of L. -/
abbrev completionAlgebra : Algebra v.FieldAt w.val.FieldAt :=
  ((namedEquiv L v w).toRingEquiv.toRingHom.comp (algebraMap v.FieldAt (B i))).toAlgebra
attribute [local instance] completionAlgebra

def lowerEquiv : B i ≃ₐ[v.FieldAt] w.val.FieldAt :=
  AlgEquiv.ofRingEquiv (f := (namedEquiv L v w).toRingEquiv) fun _ => rfl

abbrev completionFinite : Module.Finite v.FieldAt w.val.FieldAt :=
  Module.Finite.of_surjective (lowerEquiv L v w).toLinearMap (lowerEquiv L v w).surjective
attribute [local instance] completionFinite

theorem continuous_completion :
    @Continuous _ _ (fieldTopology v) (fieldTopology w.val)
      (algebraMap v.FieldAt w.val.FieldAt) := by
  suffices ∀ (j : J) (u : Place L) (h : places F L ⟨v,j⟩ = u),
      @Continuous _ _ (fieldTopology v) (fieldTopology u)
        (fun a : v.FieldAt => ((fieldEquiv L v j).trans (move L h)) (algebraMap v.FieldAt (B j) a))
      from this i w.val (named L v w)
  intro j u h
  subst u
  exact continuous_fieldEquiv L v j

/-- Compatibility with the original extension of number fields. -/
theorem completion_ground (x : F) :
    algebraMap v.FieldAt w.val.FieldAt (algebraMap F v.FieldAt x) =
      algebraMap L w.val.FieldAt (algebraMap F L x) := by
  change namedEquiv L v w (algebraMap v.FieldAt (B i) (algebraMap F v.FieldAt x)) = _
  rw [← IsScalarTower.algebraMap_apply F v.FieldAt (B i),
    IsScalarTower.algebraMap_apply F L (B i),AlgEquiv.commutes]

/-- The local tensor decomposition respecting the maps from both fields. -/
def tensor : Weil.TensorFactors F L v.FieldAt (fun w : Above L v => w.val.FieldAt) where
  equiv := (Weil.TensorFactors.canonical F L v.FieldAt).equiv.trans
    ((AlgEquiv.piCongrLeft' v.FieldAt (B) (fibre L v)).trans
      (AlgEquiv.piCongrRight (lowerEquiv L v)))
  right w x := (namedEquiv L v w).commutes x

/-- The invariant of the actual local corestriction. -/
theorem invariant_completion (b : FieldBr w.val.FieldAt) :
    canonical F v (corestrict (K := v.FieldAt) b) = canonical L w.val b := by
  let e := lowerEquiv L v w
  let x := brauerPullback (Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom)) b
  have he : brauerPullback (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)) x = b := by
    unfold x
    rw [← AddMonoidHom.comp_apply,← brauerPullback_comp,← Spec.map_comp]
    have h : CommRingCat.ofHom e.symm.toRingEquiv.toRingHom ≫
        CommRingCat.ofHom e.toRingEquiv.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext fun y => e.apply_symm_apply y)
    rw [h,Spec.map_id,brauerPullback_id]
    rfl
  have hi : ∀ (j : J) (u : Place L) (h : places F L ⟨v,j⟩ = u) (a : FieldBr (B j)),
      canonical F v (corestrict (K := v.FieldAt) a) = canonical L u (brauerPullback
        (Spec.map (CommRingCat.ofHom ((fieldEquiv L v j).trans (move L h)).toRingEquiv.toRingHom)) a) := by
    intro j u h a
    subst u
    exact invariant L v j a
  rw [← he,corestrict_equiv e x]
  exact hi i w.val (named L v w) x

end
end ConjectureE.Transfer.CompletionFactors
