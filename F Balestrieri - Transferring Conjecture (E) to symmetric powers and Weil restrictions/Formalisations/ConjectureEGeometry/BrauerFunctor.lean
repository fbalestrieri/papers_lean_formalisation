import ConjectureEGeometry.BrauerFunctorCoefficients
import ConjectureEGeometry.BrauerFunctorExt

/-! # Contravariant functoriality of the cohomological Brauer group

The comparisons for the integer and unit sheaves identify the two ends of
each extension. Applying functoriality of Ext in every degree and then
restricting in degree two to torsion gives the Brauer functor. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
universe u
noncomputable section
variable {X Y Z : Scheme.{u}}
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
private abbrev integers := AddCommGrpCat.of (ULift.{u} ℤ)
private abbrev Zsheaf (X : Scheme.{u}) := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj integers
private theorem cohomologicalPullback_formula (f : X ⟶ Y) {n : ℕ} (a : Sheaf.H.{u} (multiplicativeGroup Y) n) :
    cohomologicalPullback f n a = extPost (extPre ((inverseImageConstant f).inv.app integers) (a.mapExactFunctor (etaleInverseImage f))) (inverseImageUnits f) := rfl

/-- The identity on a scheme acts as the identity on the cohomology of units. -/
theorem cohomologicalPullback_id (X : Scheme.{u}) (n : ℕ) (a : Sheaf.H.{u} (multiplicativeGroup X) n) :
    cohomologicalPullback (𝟙 X) n a = a := by
  rw [cohomologicalPullback_formula]
  let τ := (inverseImageId X).hom
  have ha : (inverseImageConstant (𝟙 X)).inv.app integers ≫ τ.app (Zsheaf X) = 𝟙 _ := by
    change _ ≫ (inverseImageId X).hom.app _ = _
    rw [← inverseImageConstant_id X integers]
    exact (inverseImageConstant (𝟙 X)).inv_hom_id_app integers
  have hb : inverseImageUnits (𝟙 X) = τ.app (multiplicativeGroup X) ≫ 𝟙 _ := by
    rw [Category.comp_id]; exact inverseImageUnits_id X
  erw [transport_ext (etaleInverseImage (𝟙 X)) (𝟭 _) τ a ha hb, mapExt_id]
  simp [extPost, extPre]

private lemma inv_comp_of_factor {C : Type*} [Category* C] {A B D : C}
    (e : A ≅ B) (j : A ≅ D) (d : D ≅ B) (h : e.hom = j.hom ≫ d.hom) : e.inv ≫ j.hom = d.inv := by
  apply (cancel_mono d.hom).mp
  rw [Category.assoc, ← h, e.inv_hom_id, d.inv_hom_id]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
/-- Pullback on the étale cohomology of units carries a composite to the iterated pullback. -/
theorem cohomologicalPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : Sheaf.H.{u} (multiplicativeGroup Z) n) :
    cohomologicalPullback (f ≫ g) n a = cohomologicalPullback f n (cohomologicalPullback g n a) := by
  let F := etaleInverseImage f
  let G := etaleInverseImage g
  let τ := (inverseImageComp f g).hom
  have ha : (inverseImageConstant (f ≫ g)).inv.app integers ≫ τ.app (Zsheaf Z) =
      (inverseImageConstant f).inv.app integers ≫ F.map ((inverseImageConstant g).inv.app integers) :=
    inv_comp_of_factor ((inverseImageConstant (f ≫ g)).app integers) ((inverseImageComp f g).app (Zsheaf Z))
      (F.mapIso ((inverseImageConstant g).app integers) ≪≫ (inverseImageConstant f).app integers)
      (inverseImageConstant_comp f g integers)
  simp only [cohomologicalPullback_formula]
  exact transport_ext_comp G F (etaleInverseImage (f ≫ g)) τ (A := Zsheaf Z) (B := multiplicativeGroup Z)
    (U := Zsheaf Y) (V := multiplicativeGroup Y) (M := Zsheaf X) (N := multiplicativeGroup X) a
    ((inverseImageConstant g).inv.app integers) (inverseImageUnits g)
    ((inverseImageConstant f).inv.app integers) (inverseImageUnits f)
    ((inverseImageConstant (f ≫ g)).inv.app integers) (inverseImageUnits (f ≫ g))
    ha (inverseImageUnits_comp f g)

/-- Pullback by the identity is the identity on the actual cohomological Brauer group. -/
@[simp] theorem brauerPullback_id (X : Scheme.{u}) : brauerPullback (𝟙 X) = AddMonoidHom.id (Brauer X) := by
  ext a
  exact cohomologicalPullback_id X 2 a.val

/-- Brauer pullback is contravariantly functorial for arbitrary schemes. -/
theorem brauerPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    brauerPullback (f ≫ g) = (brauerPullback f).comp (brauerPullback g) := by
  ext a
  exact cohomologicalPullback_comp f g 2 a.val

/-- The image of the constants pulls back into the image of the constants. -/
theorem brauerPullback_constant {R : CommRingCat.{u}} (p : Y ⟶ Spec R) (f : X ⟶ Y) :
    constantBrauerSubgroup R p ≤ (constantBrauerSubgroup R (f ≫ p)).comap (brauerPullback f) := by
  rintro _ ⟨b, rfl⟩
  exact ⟨b, DFunLike.congr_fun (brauerPullback_comp f p) b⟩

/-- Evaluating at a section of the structure morphism retracts the constants. -/
theorem brauerPullback_section (p : X ⟶ Y) (s : Y ⟶ X) (h : s ≫ p = 𝟙 Y) :
    (brauerPullback s).comp (brauerPullback p) = AddMonoidHom.id (Brauer Y) := by
  rw [← brauerPullback_comp, h, brauerPullback_id]

end
end ConjectureEGeometry.EtaleBrauer
