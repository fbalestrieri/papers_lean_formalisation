import ConjectureEGeometry.BrauerNormBaseChange

/-! # Comparing the two iterated étale direct images

For a cartesian square of schemes, each étale test downstairs gives two
iterated pullbacks upstairs. Their comparison commutes with the two
projections and induces the comparison on arbitrary abelian sheaves.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {h : X' ⟶ X} {g : Y' ⟶ Y}
variable (cart : IsPullback h f' f g)
private abbrev firstTest (U : Y.Etale) := (etaleBaseChange g).obj U
private abbrev secondTest (U : Y.Etale) := (etaleBaseChange f).obj U
private abbrev newTest (U : Y.Etale) := (etaleBaseChange f').obj (firstTest (g := g) U)
private abbrev oldTest (U : Y.Etale) := (etaleBaseChange h).obj (secondTest (f := f) U)

def cartesianTestMap (U : Y.Etale) : (newTest (g := g) (f' := f') U).left ⟶ (secondTest (f := f) U).left :=
  pullback.lift (pullback.fst (firstTest U).hom f' ≫ pullback.fst U.hom g)
    (pullback.snd (firstTest U).hom f' ≫ h) (by
    rw [Category.assoc, pullback.condition, Category.assoc, cart.w]
    exact pullback.condition_assoc (f := (firstTest U).hom) (g := f') g)
@[reassoc (attr := simp)] theorem cartesianTestMap_fst (U : Y.Etale) :
    cartesianTestMap cart U ≫ pullback.fst U.hom f =
      pullback.fst (firstTest U).hom f' ≫ pullback.fst U.hom g := pullback.lift_fst ..
@[reassoc (attr := simp)] theorem cartesianTestMap_snd (U : Y.Etale) :
    cartesianTestMap cart U ≫ pullback.snd U.hom f =
      pullback.snd (firstTest U).hom f' ≫ h := pullback.lift_snd ..

theorem cartesianTestMap_isPullback (U : Y.Etale) :
    IsPullback (pullback.fst (firstTest U).hom f') (cartesianTestMap cart U)
      (pullback.fst U.hom g) (pullback.fst U.hom f) := by
  apply IsPullback.flip
  apply IsPullback.of_right (h₁₂ := pullback.snd U.hom f) (h₂₂ := U.hom)
  · rw [cartesianTestMap_snd, pullback.condition]
    exact (IsPullback.of_hasPullback (firstTest U).hom f').flip.paste_horiz cart
  · exact cartesianTestMap_fst cart U
  · exact (IsPullback.of_hasPullback U.hom f).flip

def iteratedTestMap (U : Y.Etale) :
    newTest (g := g) (f' := f') U ⟶ oldTest (f := f) (h := h) U :=
  MorphismProperty.Over.homMk
    (pullback.lift (cartesianTestMap cart U) (pullback.snd (firstTest U).hom f')
      (cartesianTestMap_snd cart U)) (pullback.lift_snd ..)

@[reassoc (attr := simp)] theorem iteratedTestMap_fst (U : Y.Etale) :
    (iteratedTestMap cart U).left ≫ pullback.fst (secondTest U).hom h = cartesianTestMap cart U := pullback.lift_fst ..

@[reassoc (attr := simp)] private theorem baseChangeMap_fst {Z W : Scheme.{u}} (p : Z ⟶ W) {T U : W.Etale} (a : T ⟶ U) :
    ((etaleBaseChange p).map a).left ≫ pullback.fst U.hom p = pullback.fst T.hom p ≫ a.left :=
  (etaleBaseChange_square p a).w.symm
@[reassoc (attr := simp)] private theorem baseChangeMap_snd {Z W : Scheme.{u}} (p : Z ⟶ W) {T U : W.Etale} (a : T ⟶ U) :
    ((etaleBaseChange p).map a).left ≫ pullback.snd U.hom p = pullback.snd T.hom p :=
  MorphismProperty.Over.w _
@[reassoc (attr := simp)] private theorem iteratedTestMap_snd (U : Y.Etale) :
    (iteratedTestMap cart U).left ≫ pullback.snd (secondTest U).hom h = pullback.snd (firstTest U).hom f' :=
  MorphismProperty.Over.w _

private theorem cartesianTestMap_natural {T U : Y.Etale} (a : T ⟶ U) :
    ((etaleBaseChange f').map ((etaleBaseChange g).map a)).left ≫ cartesianTestMap cart U =
      cartesianTestMap cart T ≫ ((etaleBaseChange f).map a).left := by
  apply pullback.hom_ext <;> simp [Category.assoc]

def iteratedTestTransformation :
    etaleBaseChange g ⋙ etaleBaseChange f' ⟶ etaleBaseChange f ⋙ etaleBaseChange h where
  app U := iteratedTestMap cart U
  naturality {T U} a := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · change (_ ≫ _) ≫ pullback.fst (secondTest U).hom h = (_ ≫ _) ≫ _
      simpa only [Functor.comp_map, Category.assoc, iteratedTestMap_fst, baseChangeMap_fst, iteratedTestMap_fst_assoc]
        using cartesianTestMap_natural cart a
    · change (_ ≫ _) ≫ pullback.snd (secondTest U).hom h = (_ ≫ _) ≫ _
      simp only [Functor.comp_map, Category.assoc, iteratedTestMap_snd, baseChangeMap_snd]

/-- Comparison from the two-stage direct image through X to the two-stage
direct image through Y', evaluated by restriction on the iterated test schemes. -/
def directImageSquare : etaleDirectImage h ⋙ etaleDirectImage f ⟶
    etaleDirectImage f' ⋙ etaleDirectImage g where
  app P := ⟨Functor.whiskerRight (NatTrans.op (iteratedTestTransformation cart)) P.obj⟩
  naturality {P Q} a := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (a.hom.naturality ((iteratedTestMap cart U.unop).op)).symm

end
end ConjectureEGeometry.EtaleBrauer
