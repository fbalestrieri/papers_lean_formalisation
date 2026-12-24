import ConjectureE.SheafLift.CylinderUnits

/-! # Restriction of units to the zero section on cylindrical opens -/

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

open ChowFiniteOrder CurveMap Family

variable {k : Type} [Field k] {p : Y ⟶ space k}
  {f : X ⟶ Y} {q : X ⟶ line k} {s : Y ⟶ X}

def Cylinder (f : X ⟶ Y) (U : X.Etale) : Prop :=
  IsOpenImmersion U.hom ∧ ∀ x x' : X, f x = f x' →
    x ∈ Set.range U.hom → x' ∈ Set.range U.hom

theorem Cylinder.ret (h : Cylinder f U) (hs : s ≫ f = 𝟙 Y) :
    ∃ r : U.left ⟶ pullback U.hom s, pullback.fst U.hom s ≫ r = 𝟙 _ := by
  haveI := h.1
  have e : Set.range ((U.hom ≫ f) ≫ s) ⊆ Set.range U.hom := by
    rintro _ ⟨x,rfl⟩
    apply h.2 (U.hom x) _ _ ⟨x,rfl⟩
    exact congrArg (fun m : Y ⟶ Y => m (f (U.hom x))) hs.symm
  let r := pullback.lift _ (U.hom ≫ f) (IsOpenImmersion.lift_fac U.hom _ e)
  refine ⟨r,?_⟩
  apply (cancel_mono (pullback.snd U.hom s)).mp
  rw [Category.assoc,show r ≫ pullback.snd _ _ = U.hom ≫ f from pullback.lift_snd ..,
    pullback.condition_assoc,hs,Category.comp_id,Category.id_comp]

theorem Cylinder.generic [IsIntegral Y] [Nonempty U.left] (h : Cylinder f U)
    (sq : IsPullback q f (lineBase k) p) {i : line Y.functionField ⟶ X}
    (hi : IsPullback i (lineBase Y.functionField) f (genericMorphism Y)) :
    Set.range i ⊆ Set.range U.hom := by
  haveI := h.1
  haveI : Smooth f := MorphismProperty.of_isPullback sq (smooth_line k)
  obtain ⟨u,_,e⟩ := Flat.generalizingMap (U.hom ≫ f)
    (show genericPoint Y ⤳ (U.hom ≫ f) (Classical.arbitrary U.left) from
      (genericPoint_spec Y).specializes trivial)
  rintro _ ⟨x,rfl⟩
  apply h.2 (U.hom u) _ _ ⟨u,rfl⟩
  change (U.hom ≫ f) u = (i ≫ f) x
  rw [e,hi.w,Scheme.Hom.comp_apply,
    @Subsingleton.elim (PrimeSpectrum Y.functionField) inferInstance
      (lineBase Y.functionField x) (IsLocalRing.closedPoint Y.functionField)]
  exact Scheme.fromSpecStalk_closedPoint.symm

theorem Cylinder.inj [IsIntegral Y] [Nonempty U.left] (h : Cylinder f U)
    (sq : IsPullback q f (lineBase k) p) (hs : s ≫ f = 𝟙 Y) :
    Function.Injective (unitPull (pullback.fst U.hom s)) := by
  haveI := h.1
  haveI := integral_cylinder sq
  haveI : IsIntegral U.left := isIntegral_of_isOpenImmersion (Y := X) (X := U.left) U.hom
  obtain ⟨i,H,hi⟩ := generic_line_chart sq
  let j : line Y.functionField ⟶ U.left := IsOpenImmersion.lift U.hom i (h.generic sq H)
  have hj : j ≫ U.hom = i := IsOpenImmersion.lift_fac ..
  haveI : IsDominant (j ≫ U.hom) := by rw [hj]; exact hi
  haveI := IsDominant.of_comp_of_isOpenImmersion j U.hom
  let K := Y.functionField
  let g := genericMorphism Y
  let t := H.lift (g ≫ s) (𝟙 _) (by rw [Category.assoc,hs,Category.comp_id,Category.id_comp])
  have ht : t ≫ j ≫ U.hom = g ≫ s := by rw [hj]; exact H.lift_fst ..
  let a := pullback.lift (t ≫ j) g ((Category.assoc ..).trans ht)
  have ha : a ≫ pullback.fst U.hom s = t ≫ j := pullback.lift_fst ..
  have h0 : t ≫ lineBase K = 𝟙 _ := H.lift_snd ..
  haveI : IsIntegral (line K) := (affine_isIntegral_iff _).mpr inferInstance
  intro u v e
  apply unit_inj j
  have E : unitPull t (unitPull j u) = unitPull t (unitPull j v) := by
    rw [unit_comp,unit_comp,← ha,← unit_comp,← unit_comp]
    exact congrArg (unitPull a) e
  obtain ⟨l,hu⟩ := line_units K (unitPull j u)
  obtain ⟨r,hv⟩ := line_units K (unitPull j v)
  rw [← hu,← hv,unit_comp,unit_comp,h0] at E
  erw [unit_id,unit_id] at E
  rw [← hu,← hv,E]

end
end ConjectureE.SheafLift.Pic
