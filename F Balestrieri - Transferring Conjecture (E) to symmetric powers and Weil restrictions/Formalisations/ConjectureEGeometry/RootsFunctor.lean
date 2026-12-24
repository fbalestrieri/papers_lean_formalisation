import ConjectureEGeometry.ArithmeticLefschetz
import ConjectureEGeometry.BrauerFunctor

/-! # Functoriality of finite-coefficient étale cohomology

The kernel inclusion of μₙ into the sheaf of units determines the comparison
isomorphisms on the coefficient side. Transport of extensions then supplies the
identity and composition laws in every cohomological degree.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
open KummerSequence (rootsOfUnity)
universe u
noncomputable section
variable {X Y Z : Scheme.{u}}
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
private abbrev integers := AddCommGrpCat.of (ULift.{u} ℤ)
private abbrev Zsheaf (X : Scheme.{u}) := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj integers

theorem inverseImageRoots_id (X : Scheme.{u}) (m : ℕ) :
    inverseImageRoots (𝟙 X) m = (inverseImageId X).hom.app (rootsOfUnity X m) := by
  apply (cancel_mono (kummerInclusion X m)).mp
  rw [inverseImageRoots_inclusion, inverseImageUnits_id]
  exact (inverseImageId X).hom.naturality (kummerInclusion X m)

set_option maxHeartbeats 600000 in
theorem inverseImageRoots_comp (f : X ⟶ Y) (g : Y ⟶ Z) (m : ℕ) :
    inverseImageRoots (f ≫ g) m = (inverseImageComp f g).hom.app _ ≫
      (etaleInverseImage f).map (inverseImageRoots g m) ≫ inverseImageRoots f m := by
  apply (cancel_mono (kummerInclusion X m)).mp
  rw [inverseImageRoots_inclusion, inverseImageUnits_comp]
  simp only [Category.assoc, inverseImageRoots_inclusion]
  have h := congrArg (etaleInverseImage f).map (inverseImageRoots_inclusion g m)
  simp only [Functor.map_comp] at h
  have tail := congrArg (fun q => q ≫ inverseImageUnits f) h
  simp only [Category.assoc] at tail
  refine Eq.trans ?_ (congrArg (fun q => (inverseImageComp f g).hom.app (rootsOfUnity Z m) ≫ q) tail.symm)
  simpa only [Category.assoc] using (inverseImageComp f g).hom.naturality_assoc
    (kummerInclusion Z m) ((etaleInverseImage f).map (inverseImageUnits g) ≫ inverseImageUnits f)

private theorem rootsPullback_formula (f : X ⟶ Y) (m n : ℕ) (a : Sheaf.H.{u} (rootsOfUnity Y m) n) :
    rootsPullback f m n a = extPost (extPre ((inverseImageConstant f).inv.app integers)
        (a.mapExactFunctor (etaleInverseImage f))) (inverseImageRoots f m) := rfl

@[simp] theorem rootsPullback_id (X : Scheme.{u}) (m n : ℕ) :
    rootsPullback (𝟙 X) m n = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  rw [rootsPullback_formula]
  let τ := (inverseImageId X).hom
  have ha : (inverseImageConstant (𝟙 X)).inv.app integers ≫ τ.app (Zsheaf X) = 𝟙 _ := by
    change _ ≫ (inverseImageId X).hom.app _ = _
    rw [← inverseImageConstant_id X integers]
    exact (inverseImageConstant (𝟙 X)).inv_hom_id_app integers
  have hb : inverseImageRoots (𝟙 X) m = τ.app (rootsOfUnity X m) ≫ 𝟙 _ := by
    rw [Category.comp_id]; exact inverseImageRoots_id X m
  erw [transport_ext (etaleInverseImage (𝟙 X)) (𝟭 _) τ a ha hb, mapExt_id]
  simp [extPost, extPre]

private lemma inv_comp_of_factor {C : Type*} [Category* C] {A B D : C}
    (e : A ≅ B) (j : A ≅ D) (d : D ≅ B) (h : e.hom = j.hom ≫ d.hom) : e.inv ≫ j.hom = d.inv := by
  apply (cancel_mono d.hom).mp
  rw [Category.assoc, ← h, e.inv_hom_id, d.inv_hom_id]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
theorem rootsPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) (m n : ℕ) :
    rootsPullback (f ≫ g) m n = (rootsPullback f m n).comp (rootsPullback g m n) := by
  apply AddMonoidHom.ext
  intro a
  let F := etaleInverseImage f
  let G := etaleInverseImage g
  let τ := (inverseImageComp f g).hom
  have ha : (inverseImageConstant (f ≫ g)).inv.app integers ≫ τ.app (Zsheaf Z) =
      (inverseImageConstant f).inv.app integers ≫ F.map ((inverseImageConstant g).inv.app integers) :=
    inv_comp_of_factor ((inverseImageConstant (f ≫ g)).app integers) ((inverseImageComp f g).app (Zsheaf Z))
      (F.mapIso ((inverseImageConstant g).app integers) ≪≫ (inverseImageConstant f).app integers)
      (inverseImageConstant_comp f g integers)
  simp only [AddMonoidHom.comp_apply, rootsPullback_formula]
  exact transport_ext_comp G F (etaleInverseImage (f ≫ g)) τ (A := Zsheaf Z) (B := rootsOfUnity Z m)
    (U := Zsheaf Y) (V := rootsOfUnity Y m) (M := Zsheaf X) (N := rootsOfUnity X m) a
    ((inverseImageConstant g).inv.app integers) (inverseImageRoots g m)
    ((inverseImageConstant f).inv.app integers) (inverseImageRoots f m)
    ((inverseImageConstant (f ≫ g)).inv.app integers) (inverseImageRoots (f ≫ g) m)
    ha (inverseImageRoots_comp f g m)

end
end ConjectureEGeometry.EtaleBrauer
