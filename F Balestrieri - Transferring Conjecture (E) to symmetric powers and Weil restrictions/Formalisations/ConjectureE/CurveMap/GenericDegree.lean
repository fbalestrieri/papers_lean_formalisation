import ConjectureE.CurveMap.SmoothNormality

/-! # The degree of a dominant finite morphism and its base changes -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ChowFiniteOrder
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {X Y Z T : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  [IsIntegral Z] [IsIntegral T]

/-- The extension of function fields as a morphism. -/
abbrev genericMap (f : X ⟶ Y) [IsDominant f] :
    Spec X.functionField ⟶ Spec Y.functionField :=
  Spec.map (CommRingCat.ofHom (pull f))

theorem generic_square (f : X ⟶ Y) [IsDominant f] [LocallyQuasiFinite f] :
    IsPullback (genericMorphism X) (genericMap f) f (genericMorphism Y) := by
  let v := genericMorphism Y
  let u := genericMorphism X
  let i := pullback.fst f v
  let a := pullback.lift u (genericMap f) (pull_spec f).symm
  haveI : Flat u := GenericMultiplicity.flat_fromSpecStalk _ _
  haveI : Flat v := GenericMultiplicity.flat_fromSpecStalk _ _
  have e : a ≫ i = u := pullback.lift_fst ..
  haveI : Mono a := mono_of_mono_fac e
  have sq : IsPullback (𝟙 _) a u i := IsPullback.of_horiz_isIso_mono
    ⟨(Category.id_comp u).trans e.symm⟩
  haveI : Flat a := MorphismProperty.of_isPullback sq ‹Flat u›
  haveI : IsLocallyArtinian (pullback f v) :=
    IsLocallyArtinian.of_locallyQuasiFinite (pullback.snd f v)
  haveI : Surjective a := by
    constructor
    intro z
    obtain ⟨w,hw,eh⟩ := Flat.generalizingMap i
      (show genericPoint X ⤳ i z from (genericPoint_spec X).specializes trivial)
    refine ⟨IsLocalRing.closedPoint X.functionField,i.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,e,← hw.eq,eh]
    exact Scheme.fromSpecStalk_closedPoint
  haveI := Flat.isIso_of_surjective_of_mono a
  exact IsPullback.of_iso_pullback ⟨(pull_spec f).symm⟩ (asIso a) e (pullback.lift_snd ..)

/-- Degree at the generic point, allowing ramification elsewhere. -/
def genericDegree (f : X ⟶ Y) [IsDominant f] : ℕ :=
  letI := (pull f).toAlgebra
  Module.finrank Y.functionField X.functionField

theorem genericDegree_eq (f : X ⟶ Y) [IsDominant f] [LocallyQuasiFinite f]
    (x : Spec Y.functionField) : (genericMap f).finrank x = genericDegree f := by
  letI := (pull f).toAlgebra
  haveI := finite_pull f
  exact (Scheme.Hom.finrank_SpecMap_algebraMap Y.functionField X.functionField x).trans
    (congrFun (Module.rankAtStalk_eq_finrank_of_free
      (R := Y.functionField) (M := X.functionField)) x)

theorem genericDegree_base_change (i : T ⟶ X) (b : T ⟶ Z) (f : X ⟶ Y)
    (g : Z ⟶ Y) [IsDominant f] [IsFinite f] [IsDominant i] [IsDominant g]
    [IsDominant b] (sq : IsPullback i b f g) : genericDegree b = genericDegree f := by
  haveI : IsFinite b := MorphismProperty.of_isPullback sq ‹IsFinite f›
  haveI : IsFinite (genericMap f) := MorphismProperty.of_isPullback (generic_square f)
    ‹IsFinite f›
  have e : genericMap i ≫ genericMap f = genericMap b ≫ genericMap g := by
    apply (cancel_mono (genericMorphism Y)).mp
    unfold genericMap
    rw [Category.assoc,Category.assoc,pull_spec,pull_spec,pull_spec_assoc,pull_spec_assoc,sq.w]
  have h := (generic_square b).paste_horiz sq
  rw [← pull_spec i,← pull_spec g] at h
  have t := IsPullback.of_right h e (generic_square f)
  let x := IsLocalRing.closedPoint Z.functionField
  exact (genericDegree_eq b x).symm.trans ((Scheme.Hom.finrank_of_isPullback _ _ _ _ t x).trans
    (genericDegree_eq f _))

theorem genericDegree_pos (f : X ⟶ Y) [IsDominant f] [LocallyQuasiFinite f] :
    0 < genericDegree f := by
  letI := (pull f).toAlgebra
  haveI := finite_pull f
  exact Module.finrank_pos

theorem genericDegree_mul (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    genericDegree (f ≫ g) = genericDegree g * genericDegree f := by
  letI := (pull f).toAlgebra
  letI := (pull g).toAlgebra
  letI := (pull (f ≫ g)).toAlgebra
  haveI : IsScalarTower Z.functionField Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq' (pull_comp f g)
  exact (Module.finrank_mul_finrank Z.functionField Y.functionField X.functionField).symm

end
end ConjectureE.CurveMap
