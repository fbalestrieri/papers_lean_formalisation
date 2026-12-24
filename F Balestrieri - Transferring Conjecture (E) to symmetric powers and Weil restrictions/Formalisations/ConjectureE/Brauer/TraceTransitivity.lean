import ConjectureE.Brauer.NormTransitivity
import ConjectureE.Brauer.BrauerCycle
import ConjectureEGeometry.BrauerFiniteFlatExact

/-! # Transitivity of cohomological transfer

Composition of direct images and of norms gives transitivity on
étale cohomology. Apply this to torsion in degree two for finite
extensions of characteristic-zero fields.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.BrauerFibreTrace
namespace ConjectureE.Brauer
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

section General

variable {X Y Z : Scheme.{u}} (j : Z ⟶ X) (p : X ⟶ Y)

abbrev integers := AddCommGrpCat.of (ULift.{u} ℤ)

abbrev directConstant {S T : Scheme.{u}} (g : S ⟶ T) :=
  (etaleAdj g).homEquiv _ _ ((inverseImageConstant g).hom.app integers)

theorem directConstant_comp :
    directConstant (j ≫ p) ≫ (directImageComp j p).inv.app _ =
      directConstant p ≫ (etaleDirectImage p).map (directConstant j) := by
  apply (cancel_mono ((directImageComp j p).hom.app _)).mp
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.assoc]
  simp only [directConstant, transpose_inverseImageConstant]
  apply coefficientToDirect_comp
  intro U
  change 𝟙 integers = 𝟙 integers ≫ 𝟙 integers ≫ 𝟙 integers
  simp

local instance {S T : Scheme.{u}} (g : S ⟶ T) : (etaleDirectImage g).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance (g : X ⟶ Y) [IsFinite g] [Flat g] [LocallyOfFinitePresentation g] :
    PreservesFiniteColimits (etaleDirectImage g) := finiteFlatDirectImage_exact g

variable [IsFinite j] [Flat j] [LocallyOfFinitePresentation j]
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [IsAffine X] [IsAffine Z]

theorem cohomologicalTrace_comp (hj : finiteFree j.appTop) (n : ℕ)
    (a : Sheaf.H.{u} (multiplicativeGroup Z) n) :
    finiteFlatCohomologicalTrace (j ≫ p) n a =
      finiteFlatCohomologicalTrace p n (finiteFlatCohomologicalTrace j n a) := by
  haveI := finiteFlatDirectImage_exact j
  haveI := finiteFlatDirectImage_exact (j ≫ p)
  apply transport_ext_comp (etaleDirectImage j) (etaleDirectImage p) (etaleDirectImage (j ≫ p))
    (directImageComp j p).inv a (directConstant j) (finiteFlatNorm j)
    (directConstant p) (finiteFlatNorm p) (directConstant (j ≫ p)) (finiteFlatNorm (j ≫ p))
    (directConstant_comp j p)
  rw [← finiteFlatNorm_comp j p hj, Iso.inv_hom_id_app_assoc]

theorem brauerTrace_comp (hj : finiteFree j.appTop) (a : Br Z) :
    finiteFlatBrauerTrace (j ≫ p) a = finiteFlatBrauerTrace p (finiteFlatBrauerTrace j a) :=
  Subtype.ext (cohomologicalTrace_comp j p hj 2 a.val)

end General

section Fields
variable {k K L : Type u} [Field k] [Field K] [Field L] [CharZero k] [CharZero K]
    (φ : k →+* K) (ψ : K →+* L) (hφ : φ.Finite) (hψ : ψ.Finite)

/-- Transitivity of corestriction for all cohomological
Brauer classes, with no restriction-surjectivity assumption. -/
theorem fieldTransfer_comp (a : FieldBr L) :
    fieldTransfer (ψ.comp φ) (hψ.comp hφ) a =
      fieldTransfer φ hφ (fieldTransfer ψ hψ a) := by
  let j := Spec.map (CommRingCat.ofHom ψ)
  let p := Spec.map (CommRingCat.ofHom φ)
  haveI := finiteFieldMap φ hφ
  haveI := finiteFieldMap ψ hψ
  haveI := etaleFieldMap φ hφ
  haveI := etaleFieldMap ψ hψ
  have e : Spec.map (CommRingCat.ofHom (ψ.comp φ)) = j ≫ p := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  haveI := finiteFieldMap (ψ.comp φ) (hψ.comp hφ)
  haveI := etaleFieldMap (ψ.comp φ) (hψ.comp hφ)
  have congr {X Y : Scheme.{u}} (f g : X ⟶ Y)
      [IsFinite f] [Etale f] [IsFinite g] [Etale g] (h : f = g) :
      finiteFlatBrauerTrace f = finiteFlatBrauerTrace g := by subst g; rfl
  change finiteFlatBrauerTrace (Spec.map (CommRingCat.ofHom (ψ.comp φ))) a = _
  rw [congr _ _ e]
  exact brauerTrace_comp j p (finiteFree_field j) a

theorem fieldTransfer_restrict (a : FieldBr K) :
    fieldTransfer (ψ.comp φ) (hψ.comp hφ)
      (brauerPullback (Spec.map (CommRingCat.ofHom ψ)) a) =
      fieldDegree ψ • fieldTransfer φ hφ a := by
  rw [fieldTransfer_comp φ ψ hφ hψ, fieldTransfer_pullback ψ hψ, map_nsmul]
  rfl

end Fields
end
end ConjectureE.Brauer
