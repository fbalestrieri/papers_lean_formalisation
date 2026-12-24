import ConjectureE.Hypersurface.TangentBasis

/-! # Differential parameters on arbitrary smooth stalks -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology.Adjunction
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open scoped KaehlerDifferential
open KaehlerDifferential

open SmoothDimension Hypersurface
variable {𝕜 : Type} [Field 𝕜]
variable {A R I : Type} [CommRing A] [CommRing R] {X : Scheme.{0}} {n : ℕ}

abbrev stalkScalar (p : X ⟶ Spec (.of 𝕜)) (x : X) : 𝕜 →+* X.presheaf.stalk x :=
  (Spec.preimage (X.fromSpecStalk x ≫ p)).hom

theorem stalkScalar_spec (p : X ⟶ Spec (.of 𝕜)) (x : X) :
    sp (stalkScalar p x) = X.fromSpecStalk x ≫ p := Spec.map_preimage _

theorem stalkScalar_specializes (p : X ⟶ Spec (.of 𝕜)) {x y : X} (h : x ⤳ y) :
    (X.presheaf.stalkSpecializes h).hom.comp (stalkScalar p y) = stalkScalar p x := by
  apply sp_inj
  rw [← sp_comp,stalkScalar_spec,stalkScalar_spec,← Category.assoc]
  change (Spec.map (X.presheaf.stalkSpecializes h) ≫ _) ≫ _ = _
  rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

end
end ConjectureE.GeometricCohomology.Adjunction
