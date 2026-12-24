import ConjectureE.CurveMap.IntegralGeneric
import ConjectureE.Ultra.UniversalDomains

/-! # A geometrically integral affine variety from its integral square -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ChowFiniteOrder
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {X Y Z T : Scheme.{0}} {k : Type} [Field k]

open Ultra

theorem fraction_right (F A L : Type) [Field F] [CommRing A] [IsDomain A] [Algebra F A]
    [Field L] [Algebra F L] [Algebra A L] [IsScalarTower F A L] [IsFractionRing A L]
    [IsDomain (A ⊗[F] A)] : IsDomain (A ⊗[F] L) := by
  let f := Algebra.TensorProduct.map (AlgHom.id F A) (IsScalarTower.toAlgHom F A L)
  letI : Algebra (A ⊗[F] A) (A ⊗[F] L) := f.toRingHom.toAlgebra
  haveI : IsScalarTower A (A ⊗[F] A) (A ⊗[F] L) := by
    refine IsScalarTower.of_algebraMap_eq (R := A) (S := A ⊗[F] A) (A := A ⊗[F] L) ?_
    intro a
    change a ⊗ₜ[F] (1:L) = f (a ⊗ₜ[F] (1:A))
    rw [show f = _ from rfl,Algebra.TensorProduct.map_tmul,map_one]
    rfl
  let j : A →ₐ[F] A ⊗[F] A := Algebra.TensorProduct.includeRight
  haveI : IsLocalization (A⁰.map j) (A ⊗[F] L) := by
    apply IsLocalization.tensorProduct_tensorProduct_right F A A⁰ L
    apply RingHom.ext
    intro a
    change f ((1:A) ⊗ₜ[F] a) = (1:A) ⊗ₜ[F] algebraMap A L a
    rw [show f = _ from rfl,Algebra.TensorProduct.map_tmul]
    rfl
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := A⁰.map j)
  rintro _ ⟨a,ha,rfl⟩
  have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective
    (algebraMap F A).injective
  exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff j hj).mpr (nonZeroDivisors.ne_zero ha))

theorem universal_affine (F A : Type) [Field F] [CharZero F] [CommRing A] [IsDomain A]
    [Algebra F A] [IsDomain (A ⊗[F] A)] : UniversalDomain F A := by
  let L := FractionRing A
  haveI := fraction_right F A L
  haveI : IsDomain (L ⊗[F] A) := MulEquiv.isDomain _
    (Algebra.TensorProduct.comm F L A).toMulEquiv
  haveI := fraction_square F A L
  exact (universal_of_square F L).of_injective (IsScalarTower.toAlgHom F A L)
    (IsFractionRing.injective A L)

local instance : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) IsIntegral :=
  ⟨fun e h => @IsIntegral.of_isIso _ _ h e.hom _⟩

theorem geometric_affine_of_square [IsIntegral X] [IsAffine X] [CharZero k]
    (p : X ⟶ Spec (.of k)) [IsIntegral (pullback p p)] : GeometricallyIntegral p := by
  let A := Γ(X,⊤)
  let e := X.isoSpec.inv
  letI : Algebra k A := (Spec.preimage (e ≫ p)).hom.toAlgebra
  let q := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have h : q ≫ 𝟙 _ = e ≫ p := (Category.comp_id _).trans (Spec.map_preimage (e ≫ p))
  let m := pullback.map q q p p e e (𝟙 _) h h
  haveI : IsIntegral (pullback q q) := IsIntegral.of_isIso (inv m)
  have s := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k A A)
  haveI : IsDomain (A ⊗[k] A) := (affine_isIntegral_iff _).mp
    (IsIntegral.of_isIso s.isoPullback.inv)
  constructor
  apply (geometrically_iff_of_isClosedUnderIsomorphisms (P := IsIntegral)).mpr
  intro F _ t
  letI : Algebra k F := (Spec.preimage t).hom.toAlgebra
  let j := Spec.map (CommRingCat.ofHom (algebraMap k F))
  haveI := universal_affine k A F
  haveI : IsIntegral (Spec (.of (F ⊗[k] A))) := (affine_isIntegral_iff _).mpr inferInstance
  have z := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k F A)).flip
  haveI : IsIntegral (pullback q j) := IsIntegral.of_isIso z.isoPullback.hom
  exact IsIntegral.of_isIso (pullback.map q j p t e (𝟙 _) (𝟙 _) h
    (by rw [Category.comp_id,Category.id_comp]; exact Spec.map_preimage t))

theorem square_change {i : T ⟶ X} {a : T ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    (sq : IsPullback i a f g) :
    ∃ j : pullback a a ⟶ pullback f f, IsPullback j (pullback.snd a a ≫ a)
      (pullback.snd f f ≫ f) g := by
  have c := (IsPullback.of_hasPullback a a).paste_horiz sq
  rw [← sq.w] at c
  let d := IsPullback.of_hasPullback f f
  let j := d.lift (pullback.fst a a ≫ i) (pullback.snd a a ≫ i)
    (c.w.trans (Category.assoc ..).symm)
  have e : IsPullback j (pullback.snd a a) (pullback.snd f f) i :=
    IsPullback.of_right (by rw [show j ≫ pullback.fst f f = _ from d.lift_fst ..]; exact c)
      (d.lift_snd ..) d
  exact ⟨j,e.paste_vert sq⟩

theorem generic_geometric_of_square [IsIntegral X] [IsIntegral Y] [CharZero k]
    (p : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [Smooth f] [IsAffineHom f]
    [IsIntegral (pullback f f)] :
    GeometricallyIntegral (pullback.snd f (genericMorphism Y)) := by
  haveI := generic_integral (IsPullback.of_hasPullback f (genericMorphism Y))
  let a := pullback.snd f (genericMorphism Y)
  haveI := affine_change f (genericMorphism Y)
  haveI : IsAffine (pullback f (genericMorphism Y)) := isAffine_of_isAffineHom a
  obtain ⟨j,sj⟩ := square_change (IsPullback.of_hasPullback f (genericMorphism Y))
  haveI := generic_integral sj
  let c : k →+* Y.functionField := (p.stalkMap (genericPoint Y)).hom.comp
    (StructureSheaf.toStalk k (p (genericPoint Y))).hom
  haveI : CharZero Y.functionField := charZero_of_injective_ringHom c.injective
  exact geometric_affine_of_square (k := Y.functionField) a

end
end ConjectureE.CurveMap
