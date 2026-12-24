import ConjectureE.SheafLift.PicardCylinder

/-! # Units on a relative affine line and the zero section -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Pic
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

open Family ChowFiniteOrder CurveMap
open scoped Polynomial

abbrev unitPull (p : Y ⟶ X) := Units.map p.appTop.hom.toMonoidHom

theorem unit_comp (f : S ⟶ Y) (g : Y ⟶ X) (x : Γ(X,⊤)ˣ) :
    unitPull f (unitPull g x) = unitPull (f ≫ g) x := by
  apply Units.ext
  change (g.appTop ≫ f.appTop).hom x.val = (f ≫ g).appTop.hom x.val
  rw [Scheme.Hom.comp_appTop]

theorem unit_id (x : Γ(X,⊤)ˣ) : unitPull (𝟙 X) x = x := by
  apply Units.ext
  change (Scheme.Hom.appTop (𝟙 X)).hom x.val = x.val
  simp

theorem unit_inj [IsIntegral X] [IsIntegral Y] (p : Y ⟶ X) [IsDominant p] :
    Function.Injective (unitPull p) := by
  intro u v e
  apply Units.ext
  apply germ_injective_of_isIntegral X (genericPoint X) (U := ⊤) trivial
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  haveI : Nonempty (p ⁻¹ᵁ (⊤ : X.Opens)) := ⟨⟨genericPoint Y,trivial⟩⟩
  apply (CurveMap.pull p).injective
  change CurveMap.pull p (algebraMap Γ(X,⊤) X.functionField u.val) =
    CurveMap.pull p (algebraMap Γ(X,⊤) X.functionField v.val)
  rw [CurveMap.pull_section,CurveMap.pull_section,show p.app ⊤ u.val = p.app ⊤ v.val from
    congrArg Units.val e]

theorem line_units (K : Type) [Field K] :
    Function.Surjective (unitPull (lineBase K)) := by
  intro u
  let e (R : Type) [CommRing R] := Units.mapEquiv
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toMulEquiv
  obtain ⟨v,rfl⟩ := (e K[X]).surjective u
  obtain ⟨a,ha,hv⟩ := Polynomial.isUnit_iff.mp v.isUnit
  refine ⟨e K ha.unit,?_⟩
  have he : Units.map Polynomial.C.toMonoidHom ha.unit = v := Units.ext hv
  exact (gamma_unit Polynomial.C ha.unit).trans (congrArg (e K[X]) he)

variable {k : Type} [Field k] {p : Y ⟶ space k}
  {f : X ⟶ Y} {q : X ⟶ line k}

theorem generic_line_chart [IsIntegral Y] (sq : IsPullback q f (lineBase k) p) :
    ∃ i : line Y.functionField ⟶ X,
      IsPullback i (lineBase Y.functionField) f (genericMorphism Y) ∧ IsDominant i := by
  let K := Y.functionField
  let g := genericMorphism Y
  letI : Algebra k K := (Spec.preimage (g ≫ p)).hom.toAlgebra
  obtain ⟨i,H⟩ := line_after_change p K g (Spec.map_preimage _).symm sq
  haveI : IsIntegral (line K) := (affine_isIntegral_iff _).mpr inferInstance
  haveI : Smooth f := MorphismProperty.of_isPullback sq (smooth_line k)
  haveI := generic_dominant Y
  haveI : IsIntegral X := integral_of_flat_pullback H.flip
  haveI := open_dominant_map f
  let j := H.lift (genericMorphism X) (genericMap f) (pull_spec f).symm
  haveI : IsDominant (j ≫ i) := by
    rw [show j ≫ i = genericMorphism X from H.lift_fst ..]
    exact generic_dominant X
  exact ⟨i,H,IsDominant.of_comp j i⟩

theorem integral_cylinder [IsIntegral Y] (sq : IsPullback q f (lineBase k) p) :
    IsIntegral X := by
  obtain ⟨i,H,_⟩ := generic_line_chart sq
  haveI : IsIntegral (line Y.functionField) := (affine_isIntegral_iff _).mpr inferInstance
  haveI : Smooth f := MorphismProperty.of_isPullback sq (smooth_line k)
  haveI := generic_dominant Y
  exact integral_of_flat_pullback H.flip

end
end ConjectureE.SheafLift.Pic
