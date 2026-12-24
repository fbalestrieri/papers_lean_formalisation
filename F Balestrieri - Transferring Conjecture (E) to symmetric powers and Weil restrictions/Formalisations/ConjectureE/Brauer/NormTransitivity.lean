import ConjectureEGeometry.BrauerCoproductNorm

/-! # Transitivity of the norm on units

Norm morphisms on small étale sites compose when the first map
is given by a finite free algebra on affines. This includes successive
finite extensions of fields.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Brauer
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

theorem sectionNorm_comp {A B C : CommRingCat.{u}} (p : A ⟶ B) (j : B ⟶ C)
    (hp : finiteFree p) (hj : finiteFree j) (x : Cˣ) :
    sectionNorm (p ≫ j) x = sectionNorm p (sectionNorm j x) := by
  letI : Algebra A B := p.hom.toAlgebra
  letI : Algebra B C := j.hom.toAlgebra
  letI : Algebra A C := (p ≫ j).hom.toAlgebra
  haveI : IsScalarTower A B C := .of_algebraMap_eq' rfl
  haveI : Module.Free A B := hp.2
  haveI : Module.Free B C := hj.2
  exact Units.ext (Algebra.norm_norm (R := A) (S := B) (a := x.val)).symm

theorem finiteFree_comp {A B C : CommRingCat.{u}} (p : A ⟶ B) (j : B ⟶ C)
    (hp : finiteFree p) (hj : finiteFree j) : finiteFree (p ≫ j) := by
  letI : Algebra A B := p.hom.toAlgebra
  letI : Algebra B C := j.hom.toAlgebra
  letI : Algebra A C := (p ≫ j).hom.toAlgebra
  haveI : IsScalarTower A B C := .of_algebraMap_eq' rfl
  haveI : Module.Free A B := hp.2
  haveI : Module.Free B C := hj.2
  haveI : Module.Finite A B := hp.1
  haveI : Module.Finite B C := hj.1
  exact ⟨Module.Finite.trans B C, Module.Free.trans (S := B)⟩

theorem finiteFree_baseChange {R B C E : CommRingCat.{u}} {p : R ⟶ B} {q : C ⟶ E}
    {g : R ⟶ C} {h : B ⟶ E} (sq : IsPushout g p q h) (ff : finiteFree p) : finiteFree q := by
  letI : Algebra R B := p.hom.toAlgebra
  letI : Algebra R C := g.hom.toAlgebra
  letI : Algebra C E := q.hom.toAlgebra
  letI : Algebra B E := h.hom.toAlgebra
  letI : Algebra R E := (q.hom.comp g.hom).toAlgebra
  haveI : IsScalarTower R C E := .of_algebraMap_eq' rfl
  haveI : IsScalarTower R B E := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  haveI : Algebra.IsPushout R C B E := CommRingCat.isPushout_iff_isPushout.mp sq
  haveI : Module.Free R B := ff.2
  haveI : Module.Finite R B := ff.1
  let e := Algebra.IsPushout.equiv R C B E
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, Module.Free.of_equiv e.toLinearEquiv⟩

theorem finiteFree_field {X : Scheme.{u}} [IsAffine X] {K : Type u} [Field K]
    (p : X ⟶ Spec (.of K)) [IsFinite p] : finiteFree p.appTop := by
  let e := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  have hf : IsField Γ(Spec (.of K), ⊤) := MulEquiv.isField (Field.toIsField K) e.toMulEquiv
  letI := hf.toField
  letI := p.appTop.hom.toAlgebra
  exact ⟨p.finite_appTop,inferInstance⟩

variable {X Y Z : Scheme.{u}} [IsAffine X] [IsAffine Z]
    (j : Z ⟶ X) (p : X ⟶ Y)
    [IsFinite j] [Flat j] [LocallyOfFinitePresentation j]
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]

omit [IsFinite j] [Flat j] [LocallyOfFinitePresentation j] [Flat p]
    [LocallyOfFinitePresentation p] in
theorem nested_chart (hj : finiteFree j.appTop) (U : Y.Etale) (hU : freeChart p U) :
    freeChart j ((etaleBaseChange p).obj U) := by
  haveI : IsAffine U.left := hU.1
  haveI : IsAffine ((𝟭 Scheme).obj U.left) := hU.1
  haveI : IsFinite (pullback.fst U.hom p) := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsAffine (pullback U.hom p) := isAffine_of_isAffineHom (pullback.fst U.hom p)
  haveI : IsAffine ((𝟭 Scheme).obj ((etaleBaseChange p).obj U).left) :=
    inferInstanceAs (IsAffine (pullback U.hom p))
  exact ⟨inferInstanceAs (IsAffine (pullback U.hom p)),
    finiteFree_baseChange (isPushout_appTop_of_isPullback
      (IsPullback.of_hasPullback (pullback.snd U.hom p) j)) hj⟩

/-- The determinant norm on each simultaneous free chart factors
through the norm on the iterated pullback. -/
theorem normSection_comp (hj : finiteFree j.appTop) (U : Y.Etale) (hU : freeChart p U)
    (hV : freeChart (j ≫ p) U)
    (x : Γ(pullback (pullback.snd U.hom p) j, ⊤)ˣ) :
    normSection (j ≫ p) U
      (Units.map ((etaleBaseChangeComp j p).hom.app U).left.appTop.hom.toMonoidHom x) =
    normSection p U (normSection j ((etaleBaseChange p).obj U) x) := by
  let a := pullback.fst U.hom p
  let b := pullback.fst (pullback.snd U.hom p) j
  let c := pullback.fst U.hom (j ≫ p)
  let e := ((etaleBaseChangeComp j p).hom.app U).left
  have he : e ≫ b ≫ a = c :=
    MorphismProperty.Over.pullbackComp_left_fst_fst (P := @Etale) (Q := ⊤) j p U
  haveI : IsIso e := by dsimp [e]; infer_instance
  haveI : IsIso e.appTop := inferInstanceAs (IsIso (Scheme.Γ.map e.op))
  have sq : IsPushout (𝟙 _) (a.appTop ≫ b.appTop) c.appTop e.appTop := by
    apply IsPushout.of_horiz_isIso
    constructor
    rw [Category.id_comp, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, he]
  have hb := nested_chart j p hj U hU
  rw [normSection_on_chart (j ≫ p) U hV, normSection_on_chart p U hU,
    normSection_on_chart j _ hb]
  have h := sectionNorm_natural sq (finiteFree_comp a.appTop b.appTop hU.2 hb.2) x
  exact h.trans (sectionNorm_comp a.appTop b.appTop hU.2 hb.2 x)

/-- Transitivity of the norm as a map of sheaves of abelian groups. -/
theorem finiteFlatNorm_comp (hj : finiteFree j.appTop) :
    (directImageComp j p).hom.app (multiplicativeGroup Z) ≫ finiteFlatNorm (j ≫ p) =
      (etaleDirectImage p).map (finiteFlatNorm j) ≫ finiteFlatNorm p := by
  let q := fun _ : Unit => j ≫ p
  let F := ObjectProperty.ι (simultaneousFreeCharts p q)
  letI : F.IsCoverDense Y.smallEtaleTopology := simultaneousFreeCharts_coverDense p q
  apply Sheaf.hom_ext
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := F)
    (ℱ' := multiplicativeGroup Y)).symm.injective
  apply NatTrans.ext
  funext T
  apply AddCommGrpCat.hom_ext
  ext x
  let U := F.obj T.unop
  let V := (etaleBaseChange p).obj U
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((unitsSheafIso Z).hom.app (op ((etaleBaseChange j).obj V)))).surjective x
  let t := Additive.toMul z
  change (finiteFlatNorm (j ≫ p)).hom.app (op U)
      ((multiplicativeGroup Z).obj.map (((etaleBaseChangeComp j p).hom.app U).op)
        (unitSection Z ((etaleBaseChange j).obj V) t)) =
    (finiteFlatNorm p).hom.app (op U)
      ((finiteFlatNorm j).hom.app (op V) (unitSection Z ((etaleBaseChange j).obj V) t))
  erw [map_unitSection, norm_unitSection, norm_unitSection, norm_unitSection]
  exact congrArg (unitSection Y U)
    (normSection_comp j p hj U T.unop.property.1 (T.unop.property.2 ()) t)

end
end ConjectureE.Brauer
