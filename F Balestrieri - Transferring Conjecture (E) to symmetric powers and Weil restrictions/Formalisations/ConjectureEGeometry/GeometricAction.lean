import ConjectureEGeometry.RootsFunctor
import ConjectureEGeometry.GeometricRestriction

/-! # Galois action on geometric étale cohomology

Each automorphism of the coefficient field induces a scheme automorphism after
scalar extension. These maps are natural in the scheme, and their action on
cohomology fixes every class restricted from the ground field.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
open ZeroCycles KummerSequence
universe u
noncomputable section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {X T : Scheme.{u}}

private abbrev specAutomorphism (σ : L ≃ₐ[k] L) : Spec (.of L) ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)

private theorem automorphism_over (σ : L ≃ₐ[k] L) :
    specAutomorphism σ ≫ fieldExtensionMap (K := k) L = fieldExtensionMap L := by
  unfold specAutomorphism fieldExtensionMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact σ.toAlgHom.comp_algebraMap

/-- The morphism obtained by acting on the field factor of the Cartesian square. -/
def scalarAutomorphism (p : X ⟶ Spec (.of k)) (σ : L ≃ₐ[k] L) :
    scalarExtension L p ⟶ scalarExtension L p :=
  pullback.lift (extensionProjection L p) (extensionStructure L p ≫ specAutomorphism σ)
    (by rw [Category.assoc, automorphism_over]; exact pullback.condition)

@[reassoc] theorem scalarAutomorphism_projection (p : X ⟶ Spec (.of k)) (σ : L ≃ₐ[k] L) :
    scalarAutomorphism p σ ≫ extensionProjection L p = extensionProjection L p := pullback.lift_fst ..

@[reassoc] private theorem scalarAutomorphism_structure (p : X ⟶ Spec (.of k)) (σ : L ≃ₐ[k] L) :
    scalarAutomorphism p σ ≫ extensionStructure L p = extensionStructure L p ≫ specAutomorphism σ := pullback.lift_snd ..

private theorem scalarAutomorphism_one (p : X ⟶ Spec (.of k)) :
    scalarAutomorphism p (1 : L ≃ₐ[k] L) = 𝟙 _ := by
  apply pullback.hom_ext
  · exact (scalarAutomorphism_projection p 1).trans (Category.id_comp _).symm
  · change _ ≫ extensionStructure L p = 𝟙 _ ≫ extensionStructure L p
    rw [scalarAutomorphism_structure, Category.id_comp]
    exact (congrArg (extensionStructure L p ≫ ·) (Spec.map_id (.of L))).trans (Category.comp_id _)

private theorem scalarAutomorphism_mul (p : X ⟶ Spec (.of k)) (σ τ : L ≃ₐ[k] L) :
    scalarAutomorphism p (σ * τ) = scalarAutomorphism p σ ≫ scalarAutomorphism p τ := by
  apply pullback.hom_ext
  · change _ ≫ extensionProjection L p = (_ ≫ _) ≫ extensionProjection L p
    rw [Category.assoc, scalarAutomorphism_projection, scalarAutomorphism_projection, scalarAutomorphism_projection]
  · change _ ≫ extensionStructure L p = (_ ≫ _) ≫ extensionStructure L p
    simp only [Category.assoc, scalarAutomorphism_structure, scalarAutomorphism_structure_assoc]
    apply congrArg (extensionStructure L p ≫ ·)
    unfold specAutomorphism
    rw [← Spec.map_comp]
    rfl

/-- Functoriality over k makes the base-changed morphism equivariant. -/
theorem scalarAutomorphism_natural (p : T ⟶ Spec (.of k)) (i : X ⟶ T) (σ : L ≃ₐ[k] L) :
    scalarAutomorphism (i ≫ p) σ ≫ LocalBaseChange.map L i p =
      LocalBaseChange.map L i p ≫ scalarAutomorphism p σ := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ extensionProjection L p = (_ ≫ _) ≫ extensionProjection L p
    rw [Category.assoc, LocalBaseChange.map_projection, scalarAutomorphism_projection_assoc, Category.assoc,
      scalarAutomorphism_projection, LocalBaseChange.map_projection]
  · change (_ ≫ _) ≫ extensionStructure L p = (_ ≫ _) ≫ extensionStructure L p
    rw [Category.assoc, LocalBaseChange.map_structure, scalarAutomorphism_structure,
      Category.assoc, scalarAutomorphism_structure, LocalBaseChange.map_structure_assoc]

/-- Pullback gives an additive endomorphism representation, hence acts by
automorphisms since its source is a group. -/
def rootsGaloisAction (p : X ⟶ Spec (.of k)) (m n : ℕ) :
    (L ≃ₐ[k] L) →* AddMonoid.End (Sheaf.H.{u} (rootsOfUnity (scalarExtension L p) m) n) where
  toFun σ := rootsPullback (scalarAutomorphism p σ) m n
  map_one' := by rw [scalarAutomorphism_one, rootsPullback_id]; rfl
  map_mul' σ τ := (congrArg (fun f => rootsPullback f m n) (scalarAutomorphism_mul p σ τ)).trans
    (rootsPullback_comp _ _ _ _)

/-- Arithmetic restriction is fixed pointwise by the Galois action. -/
theorem rootsGaloisAction_fixes_restriction (p : X ⟶ Spec (.of k)) (m n : ℕ) (σ : L ≃ₐ[k] L)
    (a : Sheaf.H.{u} (rootsOfUnity X m) n) :
    rootsGaloisAction p m n σ (rootsPullback (extensionProjection L p) m n a) =
      rootsPullback (extensionProjection L p) m n a := by
  change (rootsPullback _ m n).comp (rootsPullback _ m n) a = _
  rw [← rootsPullback_comp, scalarAutomorphism_projection]

end
end ConjectureEGeometry.EtaleBrauer
