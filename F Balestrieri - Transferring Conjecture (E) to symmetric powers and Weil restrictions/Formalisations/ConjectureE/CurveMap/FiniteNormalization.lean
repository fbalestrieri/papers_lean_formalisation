import ConjectureEGeometry.ChowFiniteCurveNorm

/-! # Finiteness of relative normalization for quasi-finite maps

The relative normalization of an integral variety in a dominant
quasi-finite integral variety is finite in characteristic zero.
The target can be singular. This will give a finite completion of a
nonconstant map from a curve by Zariski's main theorem.
-/

open CategoryTheory AlgebraicGeometry ConjectureEGeometry
open scoped nonZeroDivisors

namespace ConjectureE.CurveMap
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

/-- Noether normalization followed by finiteness of integral closure
in a finite separable extension of a rational function field. -/
theorem finite_integralClosure (k A K F : Type u) [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Field K] [Field F] [Algebra A K] [IsFractionRing A K]
    [Algebra A F] [Algebra K F] [IsScalarTower A K F] [FiniteDimensional K F] :
    Module.Finite A (integralClosure A F) := by
  obtain ⟨n,g,hg,fg⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let E := FractionRing R
  let N := integralClosure A F
  letI : Algebra R A := g.toRingHom.toAlgebra
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  haveI : Module.Finite R A := fg
  letI : Algebra R K := Algebra.compHom K (algebraMap R A)
  haveI : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((IsFractionRing.injective A K).comp hg)
  letI : Algebra E K := FractionRing.liftAlgebra R K
  haveI : FiniteDimensional E K := Module.Finite.of_isLocalization R A R⁰
  letI : Algebra E F := Algebra.compHom F (algebraMap E K)
  haveI : IsScalarTower E K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional E F := Module.Finite.trans K F
  letI : Algebra R F := Algebra.compHom F (algebraMap R A)
  haveI : IsScalarTower R A F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R E F := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap A F (algebraMap R A x) =
      algebraMap K F (algebraMap E K (algebraMap R E x))
    rw [← IsScalarTower.algebraMap_apply R E K, IsScalarTower.algebraMap_apply A K F]
    rfl
  letI : Algebra R N := Algebra.compHom N (algebraMap R A)
  haveI : IsScalarTower R A N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R N F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsIntegralClosure N R F := by
    refine ⟨Subtype.val_injective, fun {x} => ⟨fun hx => ⟨⟨x,hx.tower_top⟩,rfl⟩,?_⟩⟩
    rintro ⟨x,rfl⟩
    exact isIntegral_trans _ x.property
  haveI : Module.Finite R N := IsIntegralClosure.finite R E F N
  exact Module.Finite.of_restrictScalars_finite R A N

open ChowFiniteOrder

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f]

theorem generic_image : f (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  simpa only [Set.image_univ, denseRange_iff_closure_range.mp f.denseRange] using
    (genericPoint_spec X).image f.continuous

/-- The pullback of a rational function along any dominant map of
integral schemes. On curves this is the pullback used in the norm formula. -/
def pull : Y.functionField →+* X.functionField :=
  (Y.presheaf.stalkSpecializes (specializes_of_eq (generic_image f)) ≫
    f.stalkMap (genericPoint X)).hom

@[reassoc] theorem pull_spec :
    Spec.map (CommRingCat.ofHom (pull f)) ≫ genericMorphism Y = genericMorphism X ≫ f := by
  change Spec.map (_ ≫ f.stalkMap _) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, genericMorphism, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem pull_stalk (x : X) (a : Y.presheaf.stalk (f x)) :
    pull f (algebraMap _ Y.functionField a) =
      algebraMap _ X.functionField (f.stalkMap x a) := by
  let h : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  let s : genericPoint Y ⤳ f x := (genericPoint_spec Y).specializes trivial
  let t := specializes_of_eq (generic_image f)
  change f.stalkMap _ (Y.presheaf.stalkSpecializes t (Y.presheaf.stalkSpecializes s a)) = _
  have ea := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
    (Y.presheaf.stalkSpecializes_comp t s)) a
  change Y.presheaf.stalkSpecializes t (Y.presheaf.stalkSpecializes s a) = _ at ea
  rw [ea]
  exact LocallyRingedSpace.stalkSpecializes_stalkMap_apply f.toLRSHom _ _ h a

theorem pull_section (U : Y.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] (a : Γ(Y,U)) :
    pull f (algebraMap _ Y.functionField a) =
      algebraMap _ X.functionField (f.app U a) := by
  obtain ⟨x⟩ := ‹Nonempty (f ⁻¹ᵁ U)›
  let y : U := ⟨f x.val,x.property⟩
  letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf y
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  haveI := functionField_isScalarTower Y U y
  haveI := functionField_isScalarTower X (f ⁻¹ᵁ U) x
  rw [IsScalarTower.algebraMap_apply _ (Y.presheaf.stalk y.val) Y.functionField,
    IsScalarTower.algebraMap_apply _ (X.presheaf.stalk x.val) X.functionField, pull_stalk f x.val]
  exact congrArg (algebraMap _ X.functionField) (f.germ_stalkMap_apply U x.val x.property a)

omit [IsIntegral Y] in
theorem stalkIso_of_eq {x y : Y} (h : x = y) :
    IsIso (Y.presheaf.stalkSpecializes (specializes_of_eq h)) := by
  subst y
  rw [Y.presheaf.stalkSpecializes_refl]
  infer_instance

/-- Finiteness of the extension on generic stalks. -/
theorem finite_pull [LocallyQuasiFinite f] :
    letI := (pull f).toAlgebra
    FiniteDimensional Y.functionField X.functionField := by
  letI := (pull f).toAlgebra
  haveI : Algebra.QuasiFinite Y.functionField X.functionField := by
    change (pull f).QuasiFinite
    let η := genericPoint X
    let e := Y.presheaf.stalkSpecializes (specializes_of_eq (generic_image f))
    haveI : IsIso e := stalkIso_of_eq (generic_image f)
    exact (show (f.stalkMap η).hom.QuasiFinite from f.quasiFiniteAt η).comp
      (RingHom.QuasiFinite.of_finite
        (RingHom.Finite.of_surjective _ (asIso e).commRingCatIsoToRingEquiv.surjective))
  exact Module.Finite.of_quasiFinite

variable [LocallyQuasiFinite f] {k : Type u} [Field k] [CharZero k]
  (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]

include p in
theorem finite_chart (U : Y.Opens) (aff : IsAffineOpen U) [Nonempty U] :
    letI := (f.app U).hom.toAlgebra
    Module.Finite Γ(Y,U) (integralClosure Γ(Y,U) Γ(X, f ⁻¹ᵁ U)) := by
  let K := Y.functionField
  let F := X.functionField
  let A := Γ(Y,U)
  let B := Γ(X, f ⁻¹ᵁ U)
  haveI : Nonempty (f ⁻¹ᵁ U) := by
    refine ⟨genericPoint X, show f (genericPoint X) ∈ U from ?_⟩
    rw [generic_image f]
    exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  let c := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE (⊤ : (Spec (.of k)).Opens) U (by simp)
  letI : Algebra k A := c.hom.toAlgebra
  haveI : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp <|
    (p.finiteType_appLE (isAffineOpen_top _) aff (by simp)).comp
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of k)).inv).2)
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI := functionField_isFractionRing_of_isAffineOpen Y U aff
  letI : Algebra K F := (pull f).toAlgebra
  haveI : FiniteDimensional K F := finite_pull f
  letI : Algebra A B := (f.app U).hom.toAlgebra
  letI : Algebra A F := Algebra.compHom F (algebraMap A B)
  haveI : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A K F := IsScalarTower.of_algebraMap_eq fun a => (pull_section f U a).symm
  haveI : Module.Finite A (integralClosure A F) := finite_integralClosure k A K F
  let i := IsScalarTower.toAlgHom A B F
  exact Module.Finite.of_injective i.mapIntegralClosure.toLinearMap fun a b h =>
    Subtype.ext (X.germToFunctionField_injective _ (congrArg Subtype.val h))

include p in
/-- The second arrow in the Zariski main factorization is finite. -/
theorem finite_normalization [QuasiCompact f] [QuasiSeparated f] :
    IsFinite f.fromNormalization := by
  constructor
  intro U aff
  change (f.fromNormalization.app U).hom.Finite
  by_cases ne : Nonempty U
  · letI := ne
    letI := (f.app U).hom.toAlgebra
    rw [f.fromNormalization_app aff, CommRingCat.hom_comp]
    exact (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (f.normalizationObjIso aff).inv).2).comp
      (RingHom.finite_algebraMap.mpr (finite_chart f p U aff))
  · have eq : U = ⊥ := by ext x; exact ⟨fun hx => (ne ⟨x,hx⟩).elim,False.elim⟩
    subst U
    apply RingHom.Finite.of_surjective
    haveI : Subsingleton Γ(f.normalization, f.fromNormalization ⁻¹ᵁ ⊥) := by
      rw [Scheme.Hom.preimage_bot]
      infer_instance
    exact fun y => ⟨0,Subsingleton.elim _ _⟩

end
end ConjectureE.CurveMap
