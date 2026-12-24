import ConjectureEGeometry.BrauerAffineNorm
import ConjectureEGeometry.BrauerUnitsSheaf

/-! # The determinant norm on small étale sheaves

On a full cover-dense family of affine étale objects trivializing a finite
locally free algebra the determinant of multiplication is intrinsic.
Cartesian-square naturality and descent for maps into a sheaf glue these
local determinants to a morphism on all objects of the small étale site.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u v w
set_option backward.isDefEq.respectTransparency false

/-- Norm of units for the algebra structure specified by a ring map. -/
def sectionNorm {A B : CommRingCat.{u}} (p : A ⟶ B) : Bˣ →* Aˣ := by
  letI : Algebra A B := p.hom.toAlgebra
  exact Units.map (Algebra.norm A)

def finiteFree {A B : CommRingCat.{u}} (p : A ⟶ B) : Prop :=
  letI : Algebra A B := p.hom.toAlgebra
  Module.Finite A B ∧ Module.Free A B

theorem sectionNorm_natural {R B C E : CommRingCat.{u}} {p : R ⟶ B} {q : C ⟶ E}
    {g : R ⟶ C} {h : B ⟶ E} (sq : IsPushout g p q h) (ff : finiteFree p) (x : Bˣ) :
    sectionNorm q (Units.map h.hom.toMonoidHom x) = Units.map g.hom.toMonoidHom (sectionNorm p x) := by
  letI : Algebra R B := p.hom.toAlgebra
  letI : Algebra R C := g.hom.toAlgebra
  letI : Algebra C E := q.hom.toAlgebra
  letI : Algebra B E := h.hom.toAlgebra
  letI : Algebra R E := (q.hom.comp g.hom).toAlgebra
  letI : IsScalarTower R C E := .of_algebraMap_eq' rfl
  letI : IsScalarTower R B E := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  letI : Algebra.IsPushout R C B E := CommRingCat.isPushout_iff_isPushout.mp sq
  letI : Module.Free R B := ff.2
  letI : Module.Finite R B := ff.1
  let e := Algebra.IsPushout.equiv R C B E
  apply Units.ext
  change Algebra.norm C (algebraMap B E x.val) = algebraMap R C (Algebra.norm R x.val)
  have he : e (1 ⊗ₜ[R] x.val) = algebraMap B E x.val := by simp [e, Algebra.IsPushout.equiv_tmul]
  rw [← he, Algebra.norm_eq_of_algEquiv, AffineNorm.norm_baseChange]

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
private abbrev testProjection (U : Y.Etale) := pullback.fst U.hom f

/-- An affine étale object where the given finite algebra is free. -/
def freeChart (U : Y.Etale) : Prop := IsAffine U.left ∧ finiteFree (testProjection f U).appTop

variable {D : Type v} [Category.{w} D] (F : D ⥤ Y.Etale) (freeOn : ∀ U, freeChart f (F.obj U))

private def basisRawNorm : F.op ⋙ (etaleBaseChange f).op ⋙ unitsPresheaf X ⟶ F.op ⋙ unitsPresheaf Y where
  app U := AddCommGrpCat.ofHom <| (sectionNorm (testProjection f (F.obj U.unop)).appTop).toAdditive
  naturality {U V} g := by
    ext x
    haveI : IsAffine (F.obj U.unop).left := (freeOn _).1
    haveI : IsAffine ((𝟭 Scheme).obj (F.obj U.unop).left) := (freeOn _).1
    haveI : IsAffine (F.obj V.unop).left := (freeOn _).1
    haveI : IsAffine ((𝟭 Scheme).obj (F.obj V.unop).left) := (freeOn _).1
    letI : IsFinite (testProjection f (F.obj U.unop)) := MorphismProperty.pullback_fst _ _ inferInstance
    haveI : IsAffine ((etaleBaseChange f).obj (F.obj U.unop)).left := isAffine_of_isAffineHom (testProjection f (F.obj U.unop))
    have sq := isPushout_appTop_of_isPullback (etaleBaseChange_square f (F.map g.unop))
    exact sectionNorm_natural sq (freeOn _).2 x

variable [F.IsCoverDense Y.smallEtaleTopology] [F.IsLocallyFull Y.smallEtaleTopology]

/-- The determinant norm on the small étale sheaves, constructed on a
dense family of affine objects where the finite algebra is free. -/
def normOnSheaves : (etaleDirectImage f).obj (multiplicativeGroup X) ⟶ multiplicativeGroup Y :=
  ⟨Functor.IsCoverDense.sheafHom (G := F) (ℱ' := multiplicativeGroup Y)
    (Functor.whiskerLeft F.op (Functor.whiskerLeft (etaleBaseChange f).op (unitsSheafIso X).inv) ≫
      basisRawNorm f F freeOn ≫ Functor.whiskerLeft F.op (unitsSheafIso Y).hom)⟩

/-- On each affine test in the chosen basis the glued morphism sends the
section represented by a unit to the section represented by its determinant. -/
theorem normOnSheaves_on_basis (U : D)
    (x : (unitsPresheaf X).obj (op ((etaleBaseChange f).obj (F.obj U)))) :
    ((normOnSheaves f F freeOn).hom.app (op (F.obj U)))
      (((unitsSheafIso X).hom.app (op ((etaleBaseChange f).obj (F.obj U)))) x) =
    (unitsSheafIso Y).hom.app (op (F.obj U))
      ((sectionNorm (testProjection f (F.obj U)).appTop).toAdditive x) := by
  have h := Functor.IsCoverDense.sheafHom_restrict_eq (G := F) (ℱ' := multiplicativeGroup Y)
    (Functor.whiskerLeft F.op (Functor.whiskerLeft (etaleBaseChange f).op (unitsSheafIso X).inv) ≫
      basisRawNorm f F freeOn ≫ Functor.whiskerLeft F.op (unitsSheafIso Y).hom)
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h (op U))
    (((unitsSheafIso X).hom.app (op ((etaleBaseChange f).obj (F.obj U)))) x)
  change _ = (unitsSheafIso Y).hom.app _ ((sectionNorm _).toAdditive
    ((unitsSheafIso X).inv.app _ ((unitsSheafIso X).hom.app _ x))) at he
  simpa only [← ConcreteCategory.comp_apply, Iso.hom_inv_id_app, ConcreteCategory.id_apply] using he

omit [F.IsCoverDense Y.smallEtaleTopology] [F.IsLocallyFull Y.smallEtaleTopology] in
/-- The pullback of a base unit along an affine chart and its subsequent
norm multiply the additive coefficient by the geometric rank. -/
private theorem basisNorm_degree [Flat f] (m : ℕ) (rank : ∀ y, f.finrank y = m) :
    Functor.whiskerLeft F.op (unitsOnBaseChange f) ≫ basisRawNorm f F freeOn = m • 𝟙 _ := by
  ext U u
  let T := F.obj U.unop
  let t := testProjection f T
  haveI : IsAffine T.left := (freeOn _).1
  haveI : IsAffine ((𝟭 Scheme).obj T.left) := (freeOn _).1
  letI : IsFinite t := MorphismProperty.pullback_fst _ _ inferInstance
  letI : Flat t := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsAffine (pullback T.hom f) := isAffine_of_isAffineHom t
  let R := Γ((𝟭 Scheme).obj T.left, ⊤)
  let B := Γ(pullback T.hom f, ⊤)
  letI : Algebra R B := t.appTop.hom.toAlgebra
  letI : Module.Free R B := (freeOn _).2.2
  letI : Module.Finite R B := (freeOn _).2.1
  change (Units.map (Algebra.norm R (S := B)) (Units.map t.appTop.hom.toMonoidHom (Additive.toMul u))) = _
  by_cases nt : Nontrivial R
  · letI := nt
    let x := Classical.choice (PrimeSpectrum.nonempty_iff_nontrivial.mpr nt)
    let y := T.left.isoSpec.inv x
    haveI : IsFinite (Spec.map t.appTop) := (IsFinite.SpecMap_iff _).mpr t.finite_appTop
    haveI : Flat (Spec.map t.appTop) := Flat.SpecMap_iff.mpr t.flat_appTop
    have sq : IsPullback (pullback T.hom f).isoSpec.hom t (Spec.map t.appTop) T.left.isoSpec.hom :=
      IsPullback.of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality t⟩
    have h := Scheme.Hom.finrank_of_isPullback _ _ _ _ sq y
    rw [Scheme.Hom.finrank_SpecMap_eq_finrank t.finite_appTop t.flat_appTop] at h
    change t.finrank y = Module.rankAtStalk B _ at h
    rw [Module.rankAtStalk_eq_finrank_of_free] at h
    have eq : Module.finrank R B = m := h.symm.trans ((Scheme.Hom.finrank_pullback_fst f T.hom y).trans (rank _))
    apply Units.ext
    change Algebra.norm R (algebraMap R B u.toMul.val) = _
    rw [Algebra.norm_algebraMap, eq, NatTrans.app_nsmul]
    rfl
  · haveI : Subsingleton R := not_nontrivial_iff_subsingleton.mp nt
    exact @Subsingleton.elim Rˣ _ _ _

omit [IsFinite f] in
private theorem sheafUnit_compat : (unitsSheafIso Y).hom ≫ (unitsToDirectImage f).hom =
    unitsOnBaseChange f ≫ Functor.whiskerLeft (etaleBaseChange f).op (unitsSheafIso X).hom :=
  ((sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).homEquiv (unitsPresheaf Y) ((etaleDirectImage f).obj (multiplicativeGroup X))).apply_symm_apply _

/-- The composite of pullback and the sheaf norm is multiplication by the
constant degree on the entire small étale site. -/
theorem normOnSheaves_degree [Flat f] (m : ℕ) (rank : ∀ y, f.finrank y = m) :
    unitsToDirectImage f ≫ normOnSheaves f F freeOn = m • 𝟙 _ := by
  apply Sheaf.hom_ext
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := F) (ℱ' := multiplicativeGroup Y)).symm.injective
  change Functor.whiskerLeft F.op ((unitsToDirectImage f).hom ≫ (normOnSheaves f F freeOn).hom) = _
  rw [Functor.whiskerLeft_comp, normOnSheaves, Functor.IsCoverDense.sheafHom_restrict_eq]
  apply (cancel_epi (Functor.whiskerLeft F.op (unitsSheafIso Y).hom)).mp
  simp only [← Category.assoc, ← Functor.whiskerLeft_comp, sheafUnit_compat]
  rw [Category.assoc (unitsOnBaseChange f), ← Functor.whiskerLeft_comp, Iso.hom_inv_id, Functor.whiskerLeft_id',
    Category.comp_id, basisNorm_degree f F freeOn m rank]
  change (m • 𝟙 (F.op ⋙ unitsPresheaf Y)) ≫ Functor.whiskerLeft F.op (unitsSheafIso Y).hom =
    Functor.whiskerLeft F.op (unitsSheafIso Y).hom ≫ Functor.whiskerLeft F.op
      ((sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map (m • 𝟙 (multiplicativeGroup Y)))
  rw [Functor.map_nsmul, (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map_id]
  have w : Functor.whiskerLeft F.op (m • 𝟙 (multiplicativeGroup Y).obj) = m • 𝟙 _ := by
    ext U
    simp only [Functor.whiskerLeft_app, NatTrans.app_nsmul, NatTrans.id_app]
    rfl
  change (m • 𝟙 (F.op ⋙ unitsPresheaf Y)) ≫ Functor.whiskerLeft F.op (unitsSheafIso Y).hom =
    Functor.whiskerLeft F.op (unitsSheafIso Y).hom ≫ Functor.whiskerLeft F.op (m • 𝟙 (multiplicativeGroup Y).obj)
  rw [w, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

end
end ConjectureEGeometry.EtaleBrauer
