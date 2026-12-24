import ConjectureEGeometry.BrauerNormGluing

/-! # Norms for finite locally free schemes

For a finite flat morphism locally of finite presentation, every affine
étale test has a cover by principal affine neighborhoods where the finite
algebra is free. This constructs its étale sheaf norm with no chosen basis
and no assumed descent data.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

/-- Principal neighborhoods on which every further affine change of scalars
makes a given finite, flat, finitely presented algebra finite free. -/
private theorem exists_free_near {R B : CommRingCat.{u}} (p : R ⟶ B) (hf : p.hom.Finite)
    (hflat : p.hom.Flat) (hp : p.hom.FinitePresentation) (x : PrimeSpectrum R) :
    ∃ r : R, r ∉ x.asIdeal ∧ ∀ {C E : CommRingCat.{u}} {g : R ⟶ C} {q : C ⟶ E} {h : B ⟶ E},
      IsPushout g p q h → IsUnit (g r) → finiteFree q := by
  letI : Algebra R B := p.hom.toAlgebra
  letI : Module.Finite R B := hf
  letI : Algebra.FinitePresentation R B := hp
  letI : Module.Flat R B := hflat
  letI : Module.FinitePresentation R B := .of_finite_of_finitePresentation R B
  let S := x.asIdeal.primeCompl
  letI : Module.Free (Localization S) (LocalizedModule S B) := Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr, free, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers S (LocalizedModule.mkLinearMap S B) (Localization S)
  refine ⟨r, hr, ?_⟩
  intro C E g q h sq hu
  let L := Localization.Away r
  letI : Algebra R C := g.hom.toAlgebra
  letI : Algebra C E := q.hom.toAlgebra
  letI : Algebra B E := h.hom.toAlgebra
  letI : Algebra R E := (q.hom.comp g.hom).toAlgebra
  letI : IsScalarTower R C E := .of_algebraMap_eq' rfl
  letI : IsScalarTower R B E := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  letI : Algebra.IsPushout R C B E := CommRingCat.isPushout_iff_isPushout.mp sq
  letI : Algebra L C := (IsLocalization.Away.lift (S := L) r hu).toAlgebra
  letI : IsScalarTower R L C := .of_algebraMap_eq fun t => (IsLocalization.Away.lift_eq _ _ _).symm
  letI : Module.Free L (L ⊗[R] B) := Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers r) B)
  let e := (Algebra.TensorProduct.cancelBaseChange R L C C B).trans (Algebra.IsPushout.equiv R C B E)
  exact ⟨Module.Finite.of_surjective (Algebra.IsPushout.equiv R C B E).toLinearMap (Algebra.IsPushout.equiv R C B E).surjective,
    Module.Free.of_equiv e.toLinearEquiv⟩

private theorem principal_unit (T : Scheme.{u}) (r : Γ(T, ⊤)) :
    IsUnit ((T.basicOpen r).ι.appTop r) := by
  let W := T.basicOpen r
  have hu := (T.toRingedSpace.isUnit_res_basicOpen r).map W.topIso.inv.hom
  convert hu using 1
  change T.presheaf.map _ r = (T.presheaf.map _ ≫ T.presheaf.map _) r
  rw [← T.presheaf.map_comp]
  rfl

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- Every point of every étale test has an open affine neighborhood
on which the finite algebra is free. -/
theorem freeChart_neighborhood (U : Y.Etale) (x : U.left) :
    ∃ (S : Y.Etale) (b : S ⟶ U) (s : S.left), freeChart f S ∧ IsOpenImmersion b.left ∧ b.left s = x := by
  obtain ⟨R, a, ha, y, hy⟩ := U.left.exists_Spec_apply_eq x
  let T : Y.Etale := MorphismProperty.Over.mk ⊤ (a ≫ U.hom) (inferInstance : Etale (a ≫ U.hom))
  let t := pullback.fst T.hom f
  letI : IsFinite t := MorphismProperty.pullback_fst _ _ inferInstance
  letI : LocallyOfFinitePresentation t := MorphismProperty.pullback_fst _ _ inferInstance
  letI : Flat t := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsAffine T.left := inferInstanceAs (IsAffine (Spec R))
  haveI : IsAffine ((𝟭 Scheme).obj T.left) := inferInstanceAs (IsAffine (Spec R))
  haveI : IsAffine (pullback T.hom f) := isAffine_of_isAffineHom t
  haveI : IsAffine ((etaleBaseChange f).obj T).left := isAffine_of_isAffineHom t
  obtain ⟨r, hr, good⟩ := exists_free_near t.appTop t.finite_appTop t.flat_appTop t.finitePresentation_appTop (T.left.isoSpec.hom y)
  let W := T.left.basicOpen r
  have hw : y ∈ W := by rw [show W = _ from (T.left.toSpecΓ_preimage_basicOpen r).symm]; exact hr
  let S : Y.Etale := MorphismProperty.Over.mk ⊤ (W.ι ≫ T.hom) inferInstance
  let b : S ⟶ T := MorphismProperty.Over.homMk W.ι rfl
  let c : T ⟶ U := MorphismProperty.Over.homMk a rfl
  have hS : IsAffine S.left := (isAffineOpen_top T.left).basicOpen r
  haveI : IsAffine ((𝟭 Scheme).obj S.left) := hS
  have sq := isPushout_appTop_of_isPullback (etaleBaseChange_square f b)
  exact ⟨S, b ≫ c, ⟨y, hw⟩, ⟨hS, good sq (principal_unit T.left r)⟩, inferInstanceAs (IsOpenImmersion (W.ι ≫ a)), hy⟩

/-- The subcategory of all affine tests with a free pullback is cover-dense. -/
theorem freeChart_coverDense : (ObjectProperty.ι (freeChart f : ObjectProperty Y.Etale)).IsCoverDense Y.smallEtaleTopology where
  is_cover U := by
    rw [Scheme.smallEtaleTopology, Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology]
    apply (Y.mem_toGrothendieck_smallPretopology _ _).mpr
    intro x
    obtain ⟨S, b, y, hs, hb, hy⟩ := freeChart_neighborhood f U x
    let Z : ObjectProperty.FullSubcategory (freeChart f : ObjectProperty Y.Etale) := ⟨S, hs⟩
    exact ⟨S, b, y, Presieve.in_coverByImage (ObjectProperty.ι (freeChart f)) (Y := Z) b, inferInstance, hy⟩

/-- The determinant norm on the entire small étale site for every finite,
flat, locally finitely presented morphism. -/
def finiteFlatNorm : (etaleDirectImage f).obj (multiplicativeGroup X) ⟶ multiplicativeGroup Y := by
  let F := ObjectProperty.ι (freeChart f)
  letI : F.IsCoverDense Y.smallEtaleTopology := freeChart_coverDense f
  exact normOnSheaves f F (fun a => a.property)

/-- The cohomological Brauer transfer for a finite locally free cover with
exact étale direct image. The coefficient norm is constructed above. -/
def finiteFlatTransfer [PreservesFiniteColimits (etaleDirectImage f)] : Brauer X →+ Brauer Y :=
  brauerTransfer f (finiteFlatNorm f)

/-- Evaluate the actual sheaf norm on the unit group of an étale object. -/
def normSection (U : Y.Etale) (x : Γ(pullback U.hom f, ⊤)ˣ) : Γ(U.left, ⊤)ˣ :=
  Additive.toMul <| (unitsSheafIso Y).inv.app (op U) <| (finiteFlatNorm f).hom.app (op U) <|
    (unitsSheafIso X).hom.app (op ((etaleBaseChange f).obj U)) (Additive.ofMul x)

/-- Naturality of the norm on sections for arrows in a single small étale site. -/
theorem normSection_natural {T U : Y.Etale} (a : T ⟶ U) (x : Γ(pullback U.hom f, ⊤)ˣ) :
    normSection f T (Units.map ((etaleBaseChange f).map a).left.appTop.hom.toMonoidHom x) =
      Units.map a.left.appTop.hom.toMonoidHom (normSection f U x) := by
  let N := Functor.whiskerLeft (etaleBaseChange f).op (unitsSheafIso X).hom ≫ (finiteFlatNorm f).hom ≫ (unitsSheafIso Y).inv
  exact ConcreteCategory.congr_hom (N.naturality a.op) (Additive.ofMul x)

/-- The sheaf norm agrees with the determinant on every affine étale
object where the pullback algebra is free. -/
theorem normSection_on_chart (U : Y.Etale) (freeU : freeChart f U)
    (x : Γ(pullback U.hom f, ⊤)ˣ) : normSection f U x = sectionNorm (pullback.fst U.hom f).appTop x := by
  let F := ObjectProperty.ι (freeChart f)
  letI : F.IsCoverDense Y.smallEtaleTopology := freeChart_coverDense f
  let V : ObjectProperty.FullSubcategory (freeChart f) := ⟨U, freeU⟩
  have he := normOnSheaves_on_basis f F (fun a => a.property) V (Additive.ofMul x)
  change ((finiteFlatNorm f).hom.app (op U))
    ((unitsSheafIso X).hom.app (op ((etaleBaseChange f).obj U)) (Additive.ofMul x)) =
    (unitsSheafIso Y).hom.app (op U) (Additive.ofMul (sectionNorm (pullback.fst U.hom f).appTop x)) at he
  unfold normSection
  rw [he, ← ConcreteCategory.comp_apply, Iso.hom_inv_id_app, ConcreteCategory.id_apply]
  rfl

/-- Cartesian base change of the sheaf norm on affine trivializing tests
of two finite locally free covers. The horizontal morphisms can be arbitrary,
including specializations to residue fields. -/
theorem normSection_baseChange {X' Y' : Scheme.{u}} (f' : X' ⟶ Y') [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f']
    (U : Y.Etale) (W : Y'.Etale) (freeU : freeChart f U) (freeW : freeChart f' W)
    (a : W.left ⟶ U.left) (b : pullback W.hom f' ⟶ pullback U.hom f)
    (cart : IsPullback (pullback.fst W.hom f') b a (pullback.fst U.hom f))
    (x : Γ(pullback U.hom f, ⊤)ˣ) :
    normSection f' W (Units.map b.appTop.hom.toMonoidHom x) =
      Units.map a.appTop.hom.toMonoidHom (normSection f U x) := by
  haveI : IsAffine U.left := freeU.1
  haveI : IsAffine ((𝟭 Scheme).obj U.left) := freeU.1
  haveI : IsAffine W.left := freeW.1
  haveI : IsAffine ((𝟭 Scheme).obj W.left) := freeW.1
  letI : IsFinite (pullback.fst U.hom f) := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsAffine (pullback U.hom f) := isAffine_of_isAffineHom (pullback.fst U.hom f)
  rw [normSection_on_chart f' W freeW, normSection_on_chart f U freeU]
  exact sectionNorm_natural (isPushout_appTop_of_isPullback cart) freeU.2 x

/-- Norm after the canonical pullback of a unit is its degree-th power. -/
theorem finiteFlatNorm_degree (m : ℕ) (rank : ∀ y, f.finrank y = m) :
    unitsToDirectImage f ≫ finiteFlatNorm f = m • 𝟙 _ := by
  let F := ObjectProperty.ι (freeChart f)
  letI : F.IsCoverDense Y.smallEtaleTopology := freeChart_coverDense f
  exact normOnSheaves_degree f F (fun a => a.property) m rank

/-- Restriction followed by corestriction on cohomological Brauer classes
is multiplication by the constant rank. -/
theorem finiteFlatTransfer_pullback [PreservesFiniteColimits (etaleDirectImage f)]
    (m : ℕ) (rank : ∀ y, f.finrank y = m) (b : Brauer Y) :
    finiteFlatTransfer f (brauerPullback f b) = m • b :=
  brauerTransfer_pullback f _ m (finiteFlatNorm_degree f m rank) b

end
end ConjectureEGeometry.EtaleBrauer
