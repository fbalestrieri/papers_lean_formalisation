import ConjectureEGeometry.BrauerFunctorSite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
universe u
noncomputable section
variable {X Y Z : Scheme.{u}}
abbrev abSheafify (X : Scheme.{u}) := presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}
abbrev asAbSheaf (X : Scheme.{u}) (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) := (abSheafify X).obj P

def coefficientToDirect {P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} {Q : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (f : X ⟶ Y) (a : P ⟶ (etaleBaseChange f).op ⋙ Q) :
    asAbSheaf Y P ⟶ (etaleDirectImage f).obj (asAbSheaf X Q) :=
  ((sheafificationAdjunction Y.smallEtaleTopology _).homEquiv _ _).symm
    (a ≫ Functor.whiskerLeft (etaleBaseChange f).op (toSheafify _ Q))

@[reassoc] theorem coefficientToDirect_app {P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} {Q : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (f : X ⟶ Y) (a : P ⟶ (etaleBaseChange f).op ⋙ Q) (U : Y.Etaleᵒᵖ) :
    (toSheafify _ P).app U ≫ (coefficientToDirect f a).hom.app U = a.app U ≫ (toSheafify _ Q).app ((etaleBaseChange f).op.obj U) :=
  congr_app (toSheafify_sheafifyLift Y.smallEtaleTopology _ ((etaleDirectImage f).obj (asAbSheaf X Q)).property) U

theorem coefficientToDirect_id {P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (a : P ⟶ (etaleBaseChange (𝟙 X)).op ⋙ P)
    (h : ∀ U, a.app U = P.map (((etaleBaseChangeId X).hom.app U.unop).op)) :
    coefficientToDirect _ a = (directImageId X).inv.app (asAbSheaf X P) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ ((etaleDirectImage (𝟙 X)).obj _).property
  apply NatTrans.ext
  funext U
  dsimp only [NatTrans.comp_app]
  rw [coefficientToDirect_app, h U]
  exact (toSheafify X.smallEtaleTopology P).naturality _

set_option maxHeartbeats 1200000 in
theorem coefficientToDirect_comp {P : Z.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} {Q : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    {R : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : P ⟶ (etaleBaseChange g).op ⋙ Q) (b : Q ⟶ (etaleBaseChange f).op ⋙ R)
    (c : P ⟶ (etaleBaseChange (f ≫ g)).op ⋙ R)
    (h : ∀ U, c.app U = a.app U ≫ b.app ((etaleBaseChange g).op.obj U) ≫ R.map (((etaleBaseChangeComp f g).hom.app U.unop).op)) :
    coefficientToDirect _ c = coefficientToDirect _ a ≫ (etaleDirectImage g).map (coefficientToDirect _ b) ≫
      (directImageComp f g).hom.app (asAbSheaf X R) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ ((etaleDirectImage (f ≫ g)).obj _).property
  apply NatTrans.ext
  funext U
  change (toSheafify _ P).app U ≫ (coefficientToDirect _ c).hom.app U =
    (toSheafify _ P).app U ≫ (coefficientToDirect _ a).hom.app U ≫ (coefficientToDirect _ b).hom.app _ ≫ _
  erw [coefficientToDirect_app, coefficientToDirect_app_assoc, Category.assoc, coefficientToDirect_app_assoc, h U]
  let m := ((etaleBaseChangeComp f g).hom.app U.unop).op
  calc
    _ = a.app U ≫ b.app _ ≫ (R.map m ≫ (toSheafify _ R).app _) := by erw [Category.assoc (a.app U), Category.assoc (b.app _)]
    _ = a.app U ≫ b.app _ ≫ ((toSheafify _ R).app _ ≫ (sheafify _ R).map m) := by erw [(toSheafify X.smallEtaleTopology R).naturality m]; rfl
    _ = _ := by erw [Category.assoc (b.app _)]; rfl
private theorem homEquiv_comparison {C D : Type*} [Category* C] [Category* D]
    {F F' : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) (a' : F' ⊣ G) {A : C} {B : D} (h : F'.obj A ⟶ B) :
    a.homEquiv _ _ ((a.leftAdjointUniq a').hom.app A ≫ h) = a'.homEquiv _ _ h := by
  rw [a.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
  rfl

theorem inverseImageId_of_transpose {A : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (a : (etaleInverseImage (𝟙 X)).obj A ⟶ A)
    (ha : (etaleAdj (𝟙 X)).homEquiv _ _ a = (directImageId X).inv.app A) :
    a = (inverseImageId X).hom.app A := by
  let adj := (etaleAdj (𝟙 X)).ofNatIsoRight (directImageId X)
  apply (adj.homEquiv _ _).injective
  change _ = adj.homEquiv _ _ ((adj.leftAdjointUniq Adjunction.id).hom.app A)
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_ofNatIsoRight_apply, ha]
  exact (directImageId X).inv_hom_id_app A

theorem inverseImageComp_of_transpose (f : X ⟶ Y) (g : Y ⟶ Z)
    {A : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}} {B : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {C : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (a : (etaleInverseImage g).obj A ⟶ B)
    (b : (etaleInverseImage f).obj B ⟶ C) (c : (etaleInverseImage (f ≫ g)).obj A ⟶ C)
    (h : (etaleAdj (f ≫ g)).homEquiv _ _ c = (etaleAdj g).homEquiv _ _ a ≫
      (etaleDirectImage g).map ((etaleAdj f).homEquiv _ _ b) ≫ (directImageComp f g).hom.app C) :
    c = (inverseImageComp f g).hom.app A ≫ (etaleInverseImage f).map a ≫ b := by
  apply ((etaleAdj (f ≫ g)).homEquiv _ _).injective
  rw [h, inverseImageComp, homEquiv_comparison, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.comp_homEquiv]
  change _ = (etaleAdj g).homEquiv _ _ ((etaleAdj f).homEquiv _ _ (_ ≫ _)) ≫ _
  erw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, Category.assoc]

private abbrev constantPresheaf (X : Scheme.{u}) (A : AddCommGrpCat.{u}) := (Functor.const X.Etaleᵒᵖ).obj A
private def constantOnBaseChange (f : X ⟶ Y) (A : AddCommGrpCat.{u}) :
    constantPresheaf Y A ⟶ (etaleBaseChange f).op ⋙ constantPresheaf X A := 𝟙 _
private abbrev constantDirect (f : X ⟶ Y) (A : AddCommGrpCat.{u}) :=
  coefficientToDirect f (constantOnBaseChange f A)

theorem transpose_inverseImageConstant (f : X ⟶ Y) (A : AddCommGrpCat.{u}) :
    (etaleAdj f).homEquiv _ _ ((inverseImageConstant f).hom.app A) = constantDirect f A := by
  let T : Y.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y) (inferInstance : Etale (𝟙 Y))
  let t : IsTerminal T := MorphismProperty.Over.mkIdTerminal @Etale Y
  let t' := t.isTerminalObj (etaleBaseChange f) T
  let ay := constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u} t
  let ax := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} t'
  apply (ay.homEquiv _ _).injective
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (ay.comp (etaleAdj f)) ax A
  rw [Adjunction.comp_homEquiv] at h
  change (ay.homEquiv _ _) ((etaleAdj f).homEquiv _ _ (((ay.comp (etaleAdj f)).leftAdjointUniq ax).hom.app A)) = _
  erw [h]
  dsimp only [ax, ay]
  unfold constantSheafAdj
  erw [Adjunction.comp_homEquiv (constantPresheafAdj _ t) (sheafificationAdjunction Y.smallEtaleTopology _), Adjunction.comp_unit_app]
  change 𝟙 _ ≫ (toSheafify _ _).app _ = (constantPresheafAdj _ t).homEquiv _ _
    (((sheafificationAdjunction _ _).homEquiv _ _) ((coefficientToDirect _ _)))
  rw [coefficientToDirect, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  change 𝟙 _ ≫ _ = 𝟙 _ ≫ 𝟙 _ ≫ _
  simp

private theorem transpose_units (f : X ⟶ Y) :
    (etaleAdj f).homEquiv _ _ (inverseImageUnits f) = coefficientToDirect f (unitsOnBaseChange f) :=
  Equiv.apply_symm_apply _ _

theorem inverseImageUnits_id (X : Scheme.{u}) :
    inverseImageUnits (𝟙 X) = (inverseImageId X).hom.app (multiplicativeGroup X) := by
  apply inverseImageId_of_transpose
  rw [transpose_units]
  exact coefficientToDirect_id _ (fun U => rfl)

theorem inverseImageUnits_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    inverseImageUnits (f ≫ g) = (inverseImageComp f g).hom.app _ ≫
      (etaleInverseImage f).map (inverseImageUnits g) ≫ inverseImageUnits f := by
  apply inverseImageComp_of_transpose
  simp only [transpose_units]
  apply coefficientToDirect_comp
  intro U
  let units := Scheme.Γ.{u} ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp
  change units.map _ = units.map _ ≫ units.map _ ≫ units.map _
  rw [← units.map_comp, ← units.map_comp]
  exact congrArg units.map (congrArg Quiver.Hom.op (MorphismProperty.Over.pullbackComp_left_fst_fst (P := @Etale) (Q := ⊤) f g U.unop).symm)

theorem inverseImageConstant_id (X : Scheme.{u}) (A : AddCommGrpCat.{u}) :
    (inverseImageConstant (𝟙 X)).hom.app A = (inverseImageId X).hom.app _ := by
  apply inverseImageId_of_transpose
  rw [transpose_inverseImageConstant]
  exact coefficientToDirect_id _ (fun _ => rfl)

theorem inverseImageConstant_comp (f : X ⟶ Y) (g : Y ⟶ Z) (A : AddCommGrpCat.{u}) :
    (inverseImageConstant (f ≫ g)).hom.app A = (inverseImageComp f g).hom.app _ ≫
      (etaleInverseImage f).map ((inverseImageConstant g).hom.app A) ≫ (inverseImageConstant f).hom.app A := by
  apply inverseImageComp_of_transpose
  simp only [transpose_inverseImageConstant]
  apply coefficientToDirect_comp
  intro U
  change 𝟙 A = 𝟙 A ≫ 𝟙 A ≫ 𝟙 A
  simp

end
end ConjectureEGeometry.EtaleBrauer
