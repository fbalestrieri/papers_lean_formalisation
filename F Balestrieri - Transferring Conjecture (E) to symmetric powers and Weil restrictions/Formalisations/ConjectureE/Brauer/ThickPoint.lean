import ConjectureE.Brauer.NilpotentNorm

/-! # Transfer from a thickened rational point

If a finite locally free scheme over a field admits a surjective
section, its trace is its rank times restriction along that section.
This includes the spectrum of an Artin local algebra with rational
residue field.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Brauer
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

theorem norm_iso_section {X Y : Scheme.{u}} (q : X ⟶ Y) [IsIso q]
    (U : Y.Etale) (a : Γ(U.left,⊤)ˣ) :
    (finiteFlatNorm q).hom.app (op U)
      (unitSection X ((etaleBaseChange q).obj U)
        (Units.map (pullback.fst U.hom q).appTop.hom.toMonoidHom a)) =
    unitSection Y U a := by
  rw [← restriction_unitSection, ← ConcreteCategory.comp_apply]
  change ((unitsToDirectImage q ≫ finiteFlatNorm q).hom.app (op U)) (unitSection Y U a) = _
  rw [finiteFlatNorm_degree q 1 (fun y => congrFun (Scheme.Hom.finrank_eq_one_of_isIso q) y),
    one_smul]
  rfl

variable {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    (j : Spec (.of K) ⟶ X) [Surjective j]

/-- On each affine chart, the norm factors through restriction to the
point. This identity is in the category of étale sheaves. -/
theorem norm_factors [IsIso (j ≫ p)] :
    finiteFlatNorm p =
      componentUnits j p ≫ finiteFlatNorm (j ≫ p) ≫ unitsToDirectImage p ≫ finiteFlatNorm p := by
  let F := ObjectProperty.ι (freeChart p)
  letI : F.IsCoverDense (Spec (.of K)).smallEtaleTopology := freeChart_coverDense p
  apply Sheaf.hom_ext
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := F)
    (ℱ' := multiplicativeGroup (Spec (.of K)))).symm.injective
  apply NatTrans.ext
  funext T
  apply AddCommGrpCat.hom_ext
  ext x
  let U := F.obj T.unop
  let q := pullback.fst U.hom (j ≫ p)
  let e := componentTestMap p j U
  haveI : IsAffine U.left := T.unop.property.1
  haveI : IsAffine ((𝟭 Scheme).obj U.left) := T.unop.property.1
  haveI : IsIso q := by dsimp [q]; infer_instance
  haveI : IsAffine (pullback U.hom (j ≫ p)) := isAffine_of_isAffineHom q
  haveI : Surjective e := MorphismProperty.of_isPullback (component_cartesian p j U).flip
    (inferInstance : Surjective j)
  obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((unitsSheafIso X).hom.app (op ((etaleBaseChange p).obj U)))).surjective x
  let t := Additive.toMul z
  let v := Units.map (inv q ≫ e).appTop.hom.toMonoidHom t
  have eq : Units.map q.appTop.hom.toMonoidHom v = Units.map e.appTop.hom.toMonoidHom t := by
    apply Units.ext
    change q.appTop.hom ((inv q ≫ e).appTop.hom t.val) = e.appTop.hom t.val
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
      IsIso.hom_inv_id_assoc]
  have he : e.appTop ((pullback.fst U.hom p).appTop v.val) = e.appTop t.val := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop]
    dsimp only [e]
    rw [componentTestMap_fst]
    exact congrArg Units.val eq
  let s := unitSection X ((etaleBaseChange p).obj U) t
  change (finiteFlatNorm p).hom.app (op U) s =
    (finiteFlatNorm p).hom.app (op U) ((unitsToDirectImage p).hom.app (op U)
      ((finiteFlatNorm (j ≫ p)).hom.app (op U) ((componentUnits j p).hom.app (op U) s)))
  dsimp only [s]
  rw [componentUnits_on_section]
  erw [← eq, norm_iso_section, restriction_unitSection, norm_unitSection, norm_unitSection]
  exact congrArg (unitSection _ U) (normSection_scalar p U T.unop.property e t v he)

theorem trace_zero_of_restriction_zero [IsIso (j ≫ p)]
    (b : Br X) (hb : brauerPullback j b = 0) : finiteFlatBrauerTrace p b = 0 := by
  letI := finiteFlatDirectImage_exact p
  letI := finiteFlatDirectImage_exact (j ≫ p)
  apply Subtype.ext
  change cohomologicalTransfer p (finiteFlatNorm p) 2 b.val = 0
  have he : cohomologicalPullback j 2 b.val = 0 := congrArg Subtype.val hb
  rw [norm_factors p j, cohomologicalTransfer_component j p, he, map_zero]

theorem trace_thickPoint (h : j ≫ p = 𝟙 _) (n : ℕ) (rank : ∀ y, p.finrank y = n) (b : Br X) :
    finiteFlatBrauerTrace p b = n • brauerPullback j b := by
  haveI : IsIso (j ≫ p) := by rw [h]; infer_instance
  haveI := finiteFlatDirectImage_exact p
  have he : brauerPullback j (b - brauerPullback p (brauerPullback j b)) = 0 := by
    rw [map_sub, ← AddMonoidHom.comp_apply, brauerPullback_section p j h,
      AddMonoidHom.id_apply, sub_self]
  have hz := trace_zero_of_restriction_zero p j _ he
  rw [map_sub, sub_eq_zero] at hz
  exact hz.trans (finiteFlatTransfer_pullback p n rank _)

end
end ConjectureE.Brauer
