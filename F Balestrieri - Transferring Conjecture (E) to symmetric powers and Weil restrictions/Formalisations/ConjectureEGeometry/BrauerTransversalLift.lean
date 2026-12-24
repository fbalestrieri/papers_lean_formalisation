import ConjectureEGeometry.BrauerWeilTransversal
import ConjectureEGeometry.BrauerFiniteFlatNorm

/-! # A simultaneous étale section on a finite free chart

The Weil restriction of an affine étale covering gives an étale covering of
the base. Its counit factors the base-changed test through the chosen cover,
over the entire finite fibre, including points of ramification.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

omit [Flat f] [LocallyOfFinitePresentation f] in
theorem freeChart_lift_cover (W : Y.Etale) (hW : freeChart f W)
    (V : X.Etale) (a : V ⟶ (etaleBaseChange f).obj W)
    [IsAffine V.left] [Etale a.left] [Surjective a.left] (w : W.left) :
    ∃ (T : Y.Etale) (g : T ⟶ W) (t : T.left) (s : (etaleBaseChange f).obj T ⟶ V),
      Etale g.left ∧ g.left t = w ∧ s ≫ a = (etaleBaseChange f).map g := by
  let P := pullback W.hom f
  let j := pullback.fst W.hom f
  haveI : IsAffine W.left := hW.1
  haveI : IsAffine ((𝟭 Scheme).obj W.left) := hW.1
  haveI : IsFinite j := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsAffine P := isAffine_of_isAffineHom j
  haveI : IsAffine ((etaleBaseChange f).obj W).left := isAffine_of_isAffineHom j
  let R := Γ(W.left, ⊤)
  let K := Γ(P, ⊤)
  let A := Γ(V.left, ⊤)
  letI : Algebra R K := j.appTop.hom.toAlgebra
  letI : Algebra K A := a.left.appTop.hom.toAlgebra
  letI : Module.Free R K := hW.2.2
  letI : Module.Finite R K := hW.2.1
  letI : Algebra.Etale K A := HasRingHomProperty.appTop (P := @Etale) _ (inferInstance : Etale a.left)
  letI : Module.FaithfullyFlat K A := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine a.left).mp
    ⟨inferInstance,inferInstance⟩
  let b := Module.Free.chooseBasis R K
  let B := WeilAffine.affineRing b A
  let c := Spec.map (CommRingCat.ofHom (algebraMap R B))
  obtain ⟨hc,sc⟩ := WeilAffine.affineRing_etaleTransversal b A
  haveI : Etale c := hc
  let d := c ≫ W.left.isoSpec.inv
  haveI : Etale d := inferInstanceAs (Etale (c ≫ W.left.isoSpec.inv))
  let T : Y.Etale := MorphismProperty.Over.mk ⊤ (d ≫ W.hom) inferInstance
  let g : T ⟶ W := MorphismProperty.Over.homMk d rfl
  obtain ⟨t,ht⟩ := sc.surj (W.left.isoSpec.hom w)
  have covers : d t = w := (congrArg (W.left.isoSpec.inv ·) ht).trans (congr($(W.left.isoSpec.hom_inv_id) w))
  let l := pullback.fst T.hom f
  let m := ((etaleBaseChange f).map g).left
  have square : l ≫ d = m ≫ j := (etaleBaseChange_square f g).w
  have liftEq : l ≫ c = (m ≫ P.isoSpec.hom) ≫ Spec.map j.appTop := by
    rw [Category.assoc, Scheme.isoSpec_hom_naturality j, ← Category.assoc, ← square]
    simp [d, Category.assoc]
  let e := pullback.lift l (m ≫ P.isoSpec.hom) liftEq
  let u := e ≫ WeilAffine.schemeEvaluation b A ≫ V.left.isoSpec.inv
  have hu : u ≫ a.left = m := by
    apply (cancel_mono P.isoSpec.hom).mp
    rw [Category.assoc]
    erw [← Scheme.isoSpec_hom_naturality a.left]
    change (e ≫ WeilAffine.schemeEvaluation b A ≫ V.left.isoSpec.inv) ≫ V.left.isoSpec.hom ≫ Spec.map a.left.appTop = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (congrArg (e ≫ ·) (WeilAffine.schemeEvaluation_over b A)).trans (pullback.lift_snd _ _ _)
  let s : (etaleBaseChange f).obj T ⟶ V := MorphismProperty.Over.homMk u (by
    rw [← MorphismProperty.Over.w a, ← Category.assoc, hu]
    exact MorphismProperty.Over.w ((etaleBaseChange f).map g))
  exact ⟨T,g,t,s,inferInstanceAs (Etale d),covers,MorphismProperty.Over.Hom.ext hu⟩

end
end ConjectureEGeometry.EtaleBrauer
