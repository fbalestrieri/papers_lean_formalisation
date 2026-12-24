import ConjectureEGeometry.BrauerBaseChangeSite

/-! # Base change on the two coefficient sheaves

A constant section pulls back to the same constant through either iterated
direct image. For the sheaf of units, the corresponding square is the
base-change formula for the determinant norm on each étale test scheme.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {h : X' ⟶ X} {g : Y' ⟶ Y}

abbrev constantDiagonal (p : X ⟶ Y) (A : AddCommGrpCat.{u}) :=
  ((etaleAdj p).homEquiv _ _) ((inverseImageConstant p).hom.app A)
private abbrev rawConstant (S : Scheme.{u}) (A : AddCommGrpCat.{u}) := (Functor.const S.Etaleᵒᵖ).obj A
private abbrev constantSection (S : Scheme.{u}) (A : AddCommGrpCat.{u}) (U : S.Etaleᵒᵖ) :=
  (toSheafify S.smallEtaleTopology (rawConstant S A)).app U

@[reassoc] private theorem constantDiagonal_section (p : X ⟶ Y) (A : AddCommGrpCat.{u}) (U : Y.Etaleᵒᵖ) :
    constantSection Y A U ≫ (constantDiagonal p A).hom.app U =
      constantSection X A ((etaleBaseChange p).op.obj U) := by
  rw [constantDiagonal, transpose_inverseImageConstant]
  exact (coefficientToDirect_app p (P := rawConstant Y A) (Q := rawConstant X A) (𝟙 _) U).trans (Category.id_comp _)

theorem constantDiagonal_square (cart : IsPullback h f' f g) (A : AddCommGrpCat.{u}) :
    constantDiagonal f A ≫ (etaleDirectImage f).map (constantDiagonal h A) ≫
      (directImageSquare cart).app ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u}).obj A) =
      constantDiagonal g A ≫ (etaleDirectImage g).map (constantDiagonal f' A) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ ((etaleDirectImage g).obj _).property
  apply NatTrans.ext
  funext U
  change constantSection Y A U ≫ (constantDiagonal f A).hom.app U ≫ (constantDiagonal h A).hom.app _ ≫
      (sheafify X'.smallEtaleTopology (rawConstant X' A)).map ((iteratedTestMap cart U.unop).op) =
    constantSection Y A U ≫ (constantDiagonal g A).hom.app U ≫ (constantDiagonal f' A).hom.app _
  rw [constantDiagonal_section_assoc, constantDiagonal_section_assoc, constantDiagonal_section_assoc, constantDiagonal_section]
  exact ((Category.id_comp _).symm.trans ((toSheafify X'.smallEtaleTopology (rawConstant X' A)).naturality ((iteratedTestMap cart U.unop).op))).symm

abbrev unitSection (S : Scheme.{u}) (U : S.Etale) (x : Γ(U.left, ⊤)ˣ) :=
  (unitsSheafIso S).hom.app (op U) (Additive.ofMul x)

theorem restriction_unitSection (p : X ⟶ Y) (U : Y.Etale) (x : Γ(U.left, ⊤)ˣ) :
    (unitsToDirectImage p).hom.app (op U) (unitSection Y U x) =
      unitSection X ((etaleBaseChange p).obj U) (Units.map (pullback.fst U.hom p).appTop.hom.toMonoidHom x) :=
  ConcreteCategory.congr_hom (coefficientToDirect_app p (unitsOnBaseChange p) (op U)) (Additive.ofMul x)

theorem map_unitSection {S : Scheme.{u}} {U V : S.Etale} (a : V ⟶ U) (x : Γ(U.left, ⊤)ˣ) :
    (multiplicativeGroup S).obj.map a.op (unitSection S U x) =
      unitSection S V (Units.map a.left.appTop.hom.toMonoidHom x) :=
  (ConcreteCategory.congr_hom ((unitsSheafIso S).hom.naturality a.op) (Additive.ofMul x)).symm

theorem norm_unitSection (p : X ⟶ Y) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    (U : Y.Etale) (x : Γ(pullback U.hom p, ⊤)ˣ) :
    (finiteFlatNorm p).hom.app (op U) (unitSection X ((etaleBaseChange p).obj U) x) =
      unitSection Y U (normSection p U x) := by
  change _ = (unitsSheafIso Y).hom.app (op U) ((unitsSheafIso Y).inv.app (op U) _)
  rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app, ConcreteCategory.id_apply]

/-- Pulling a unit through a cartesian square and then taking its norm
agrees with restricting the original norm. This is an equality of sheaf morphisms. -/
theorem finiteFlatNorm_square (cart : IsPullback h f' f g) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] :
    finiteFlatNorm f ≫ unitsToDirectImage g =
      (etaleDirectImage f).map (unitsToDirectImage h) ≫ (directImageSquare cart).app (multiplicativeGroup X') ≫
        (etaleDirectImage g).map (finiteFlatNorm f') := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  ext x
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso ((unitsSheafIso X).hom.app (op ((etaleBaseChange f).obj U.unop)))).surjective x
  let V := (etaleBaseChange f).obj U.unop
  let W := (etaleBaseChange g).obj U.unop
  change (unitsToDirectImage g).hom.app U ((finiteFlatNorm f).hom.app U (unitSection X V (Additive.toMul z))) =
    (finiteFlatNorm f').hom.app (op W) ((multiplicativeGroup X').obj.map (iteratedTestMap cart U.unop).op
      ((unitsToDirectImage h).hom.app (op V) (unitSection X V (Additive.toMul z))))
  rw [norm_unitSection, restriction_unitSection, restriction_unitSection, map_unitSection, norm_unitSection]
  apply congrArg (unitSection Y' W)
  have he : Units.map (iteratedTestMap cart U.unop).left.appTop.hom.toMonoidHom
      (Units.map (pullback.fst V.hom h).appTop.hom.toMonoidHom (Additive.toMul z)) =
        Units.map (cartesianTestMap cart U.unop).appTop.hom.toMonoidHom (Additive.toMul z) := by
    change Units.map ((iteratedTestMap cart U.unop).left ≫ pullback.fst V.hom h).appTop.hom.toMonoidHom _ = _
    rw [iteratedTestMap_fst cart U.unop]
    rfl
  exact (normSection_cartesian f f' _ _ (cartesianTestMap_isPullback cart U.unop) (Additive.toMul z)).symm.trans
    (congrArg (normSection f' W) he.symm)

end
end ConjectureEGeometry.EtaleBrauer
