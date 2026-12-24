import ConjectureEGeometry.EtaleBrauer
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! # Change of small étale site

Base change along a scheme morphism sends étale schemes and étale covers to
étale schemes and étale covers. Pulling back regular functions on each member
of this functor gives the coefficient morphism Gₘ,Y → f_*Gₘ,X.

Enlarge the affine étale basis by the terminal object and close it under
pullbacks. This gives an essentially small dense subsite with finite limits.
On this basis inverse image is obtained by a filtered left Kan extension
and sheafification, hence is exact. Applying this functor to Ext and
restricting to torsion gives the cohomological Brauer pullback.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
universe u
noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

abbrev etaleBaseChange : Y.Etale ⥤ X.Etale := MorphismProperty.Over.pullback @Etale ⊤ f

/-- The site-level base change along a composite is the iterated base change. -/
def etaleBaseChangeComp {Z : Scheme.{u}} (g : Y ⟶ Z) :
    etaleBaseChange (f ≫ g) ≅ etaleBaseChange g ⋙ etaleBaseChange f :=
  MorphismProperty.Over.pullbackComp f g

instance : PreservesFiniteLimits (etaleBaseChange f) :=
  inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback @Etale ⊤ f))

/-- The natural square for a morphism between étale objects is cartesian. -/
theorem etaleBaseChange_square {A B : Y.Etale} (g : A ⟶ B) :
    IsPullback (pullback.fst A.hom f) ((etaleBaseChange f).map g).left g.left (pullback.fst B.hom f) := by
  apply IsPullback.of_bot (v₂₁ := pullback.snd B.hom f) (v₂₂ := B.hom) (h₃₁ := f)
  · convert! IsPullback.of_hasPullback A.hom f using 1
    · exact pullback.lift_snd _ _ _
    · exact MorphismProperty.Over.w g
  · exact (pullback.lift_fst _ _ _).symm
  · exact IsPullback.of_hasPullback B.hom f

open MorphismProperty in
private theorem smallEtale_cover_iff {S : Scheme.{u}} (A : S.Etale) (R : Sieve A) :
    R ∈ S.smallEtaleTopology A ↔ ∀ x : A.left, ∃ (B : S.Etale) (g : B ⟶ A) (y : B.left),
      R g ∧ Etale g.left ∧ g.left y = x := by
  rw [Scheme.smallEtaleTopology, Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology]
  exact S.mem_toGrothendieck_smallPretopology A R

/-- If étale arrows cover A, their base changes cover A ×_Y X. -/
theorem etaleBaseChange_coverPreserving : CoverPreserving Y.smallEtaleTopology X.smallEtaleTopology
    (etaleBaseChange f) where
  cover_preserve {A R} h := by
    apply (smallEtale_cover_iff _ _).mpr
    intro x
    obtain ⟨B, g, y, hg, heg, hy⟩ := (smallEtale_cover_iff A R).mp h (pullback.fst A.hom f x)
    obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback (etaleBaseChange_square f g) y x hy
    refine ⟨_, (etaleBaseChange f).map g, z, ?_, ?_, hz⟩
    · exact ⟨B, g, 𝟙 _, hg, (Category.id_comp _).symm⟩
    · exact MorphismProperty.overPullbackMap (P := @Etale) f ((MorphismProperty.Over.forget @Etale ⊤ Y).map g) heg

instance : (etaleBaseChange f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology := by
  letI : Functor.PreservesOneHypercovers.{u+1} (etaleBaseChange f) Y.smallEtaleTopology X.smallEtaleTopology :=
    Functor.PreservesOneHypercovers.of_coverPreserving (etaleBaseChange_coverPreserving f)
  infer_instance

/-- Direct image on small étale sheaves of abelian groups. -/
abbrev etaleDirectImage : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  (etaleBaseChange f).sheafPushforwardContinuous _ _ _

private abbrev globalUnits := Scheme.Γ.{u} ⋙ forget₂ CommRingCat CommMonCat ⋙
  CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

def unitsOnBaseChange : unitsPresheaf Y ⟶ (etaleBaseChange f).op ⋙ unitsPresheaf X where
  app U := globalUnits.map (pullback.fst U.unop.hom f).op
  naturality {U V} g := by
    change globalUnits.map g.unop.left.op ≫ globalUnits.map _ =
      globalUnits.map _ ≫ globalUnits.map _
    rw [← globalUnits.map_comp, ← globalUnits.map_comp]
    exact congrArg globalUnits.map (congrArg Quiver.Hom.op (etaleBaseChange_square f g.unop).w)

/-- The canonical coefficient morphism Gₘ,Y → f_*Gₘ,X, on small étale sheaves. -/
def unitsToDirectImage : multiplicativeGroup Y ⟶ (etaleDirectImage f).obj (multiplicativeGroup X) :=
  ((sheafificationAdjunction Y.smallEtaleTopology _).homEquiv _ _).symm
    (unitsOnBaseChange f ≫ Functor.whiskerLeft (etaleBaseChange f).op
      (toSheafify X.smallEtaleTopology (unitsPresheaf X)))

section Basis
variable (Y : Scheme.{u})
private abbrev finalEtale : Y.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y) (inferInstance : Etale (𝟙 Y))
private abbrev etaleSeeds : ObjectProperty Y.Etale :=
  ((⊤ : ObjectProperty Y.AffineEtale).map (Scheme.AffineEtale.Spec Y)) ⊔ ObjectProperty.singleton (finalEtale Y)
private abbrev basisProperty := (etaleSeeds Y).limitClosure WalkingCospan
private abbrev EtaleBasis := (basisProperty Y).FullSubcategory
private abbrev basisInclusion := (basisProperty Y).ι
private instance : EssentiallySmall.{u} (EtaleBasis Y) := by unfold EtaleBasis basisProperty etaleSeeds ObjectProperty.limitClosure; infer_instance
private def affineBasisObject (A : Y.AffineEtale) : EtaleBasis Y :=
  ⟨(Scheme.AffineEtale.Spec Y).obj A, ObjectProperty.limitsClosure.of_mem _ (Or.inl ⟨A, trivial, ⟨Iso.refl _⟩⟩)⟩
private def finalBasisObject : EtaleBasis Y :=
  ⟨finalEtale Y, ObjectProperty.limitsClosure.of_mem _ (Or.inr (by simp [finalEtale]))⟩
private def finalBasisObject_isTerminal : IsTerminal (finalBasisObject Y) :=
  IsTerminal.isTerminalOfObj (basisInclusion Y) _ (MorphismProperty.Over.mkIdTerminal @Etale Y)
private instance : HasTerminal (EtaleBasis Y) := (finalBasisObject_isTerminal Y).hasTerminal
private instance : HasPullbacks (EtaleBasis Y) := by unfold EtaleBasis; infer_instance
private instance : HasFiniteLimits (EtaleBasis Y) := hasFiniteLimits_of_hasTerminal_and_pullbacks
private instance : PreservesLimit (Functor.empty.{0} (EtaleBasis Y)) (basisInclusion Y) :=
  preservesLimit_of_preserves_limit_cone (finalBasisObject_isTerminal Y)
    ((isLimitMapConeEmptyConeEquiv _ _).symm (MorphismProperty.Over.mkIdTerminal @Etale Y))
private instance : PreservesLimitsOfShape WalkingCospan (basisInclusion Y) := by unfold basisInclusion; infer_instance
private instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) (basisInclusion Y) := preservesLimitsOfShape_pempty_of_preservesTerminal _
private instance : PreservesFiniteLimits (basisInclusion Y) := preservesFiniteLimits_of_preservesTerminal_and_pullbacks _
private instance : (basisInclusion Y).IsCoverDense Y.smallEtaleTopology where
  is_cover U := by
    apply Y.smallEtaleTopology.superset_covering _ (Functor.is_cover_of_isCoverDense (Scheme.AffineEtale.Spec Y) Y.smallEtaleTopology U)
    rintro V g ⟨d⟩
    exact ⟨⟨affineBasisObject Y d.obj, d.lift, d.map, d.fac⟩⟩
private abbrev basisTopology := (basisInclusion Y).inducedTopology Y.smallEtaleTopology
private instance : (basisInclusion Y).IsDenseSubsite (basisTopology Y) Y.smallEtaleTopology := by dsimp [basisTopology]; infer_instance
private instance : Functor.IsOneHypercoverDense.{u} (basisInclusion Y) (basisTopology Y) Y.smallEtaleTopology :=
  Functor.IsOneHypercoverDense.of_hasPullbacks fun U => by
    let H := Functor.oneHypercoverDenseData.{u} (Scheme.AffineEtale.Spec Y) (Scheme.AffineEtale.topology Y) Y.smallEtaleTopology U
    exact ⟨H.I₀, fun i => affineBasisObject Y (H.X i), H.f, H.mem₀⟩
private instance : HasSheafify (basisTopology Y) AddCommGrpCat.{u} := hasSheafifyEssentiallySmallSite.{u} _ _
private instance : ((basisInclusion Y).sheafPushforwardContinuous AddCommGrpCat.{u} (basisTopology Y) Y.smallEtaleTopology).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense _ _ _ _
private abbrev basisSheafEquiv := ((basisInclusion Y).sheafPushforwardContinuous AddCommGrpCat.{u} (basisTopology Y) Y.smallEtaleTopology).asEquivalence.symm
end Basis

private abbrev basisBaseChange := basisInclusion Y ⋙ etaleBaseChange f
private instance : (basisBaseChange f).IsContinuous (basisTopology Y) X.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ Y.smallEtaleTopology _
private instance (A : X.Etaleᵒᵖ) : HasColimitsOfShape (CostructuredArrow (basisBaseChange f).op A) AddCommGrpCat.{u} := by
  apply hasColimitsOfShape_of_essentiallySmall.{u}
private abbrev basisDirectImage := (basisBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u} (basisTopology Y) X.smallEtaleTopology
instance : (etaleDirectImage f).IsRightAdjoint := by
  let e := basisSheafEquiv Y
  have i : (etaleDirectImage f ⋙ e.inverse) ≅ basisDirectImage f := Iso.refl _
  haveI : (basisDirectImage f).IsRightAdjoint := by unfold basisDirectImage; infer_instance
  haveI : (etaleDirectImage f ⋙ e.inverse).IsRightAdjoint := Functor.isRightAdjoint_of_iso i.symm
  exact Functor.isRightAdjoint_of_iso (Functor.associator _ e.inverse e.functor ≪≫ Functor.isoWhiskerLeft _ e.counitIso ≪≫ Functor.rightUnitor _)

/-- Inverse image of étale sheaves of abelian groups. -/
abbrev etaleInverseImage := (etaleBaseChange f).sheafPullback AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology

/- Evaluation of a left Kan extension is a colimit on the comma category.
This is the proof of mathlib's `lanEvaluationIsoColim`, with the universe
of the values independent of the object universes of the two sites. -/
set_option backward.isDefEq.respectTransparency false in
private def lanAt {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (A : Type*) [Category* A] (X : D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow F X) A] :
    F.lan ⋙ (evaluation D A).obj X ≅
      (Functor.whiskeringLeft _ _ A).obj (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents (fun G =>
    IsColimit.coconePointUniqueUpToIso
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X)
    (colimit.isColimit _)) (fun {G₁ G₂} φ => by
      apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G₁ X).hom_ext
      intro T
      have h₁ := fun (G : C ⥤ A) => IsColimit.comp_coconePointUniqueUpToIso_hom
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X) (colimit.isColimit _) T
      have h₂ := congr_app (F.lanUnit.naturality φ) T.left
      dsimp at h₁ h₂ ⊢
      simp only [Category.assoc] at h₁ ⊢
      simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
      rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
        ι_colimMap, Functor.whiskerLeft_app]
      rfl)
private theorem filteredLan {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [EssentiallySmall.{u} C] [LocallySmall.{u} D] [RepresentablyFlat F]
    [∀ V : Dᵒᵖ, HasColimitsOfShape (CostructuredArrow F.op V) AddCommGrpCat.{u}] :
    PreservesFiniteLimits (F.op.lan : _ ⥤ Dᵒᵖ ⥤ AddCommGrpCat.{u}) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation (F.op.lan : _ ⥤ Dᵒᵖ ⥤ AddCommGrpCat.{u}) J
  intro V
  let I := CostructuredArrow F.op V
  haveI : IsFiltered I := IsFiltered.of_equivalence (structuredArrowOpEquivalence F V.unop)
  let e := equivSmallModel.{u} I
  haveI : IsFiltered (SmallModel.{u} I) := IsFiltered.of_equivalence e
  haveI : HasExactColimitsOfShape I AddCommGrpCat.{u} := HasExactColimitsOfShape.of_domain_equivalence _ e.symm
  exact preservesLimitsOfShape_of_natIso (lanAt F.op AddCommGrpCat.{u} V).symm
private abbrev inverseAdjunction := (etaleBaseChange f).sheafAdjunctionContinuous AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology
/-- The inverse image on small étale abelian sheaves is left exact for every scheme morphism. -/
instance inverseImage_preservesFiniteLimits : PreservesFiniteLimits (etaleInverseImage f) := by
  haveI : RepresentablyFlat (basisBaseChange f) := flat_of_preservesFiniteLimits _
  haveI : PreservesFiniteLimits ((basisBaseChange f).op.lan : _ ⥤ X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) := filteredLan _
  let e := basisSheafEquiv Y
  let a := (basisBaseChange f).sheafAdjunctionContinuous AddCommGrpCat.{u} (basisTopology Y) X.smallEtaleTopology
  let i : (etaleDirectImage f ⋙ e.inverse) ≅ basisDirectImage f := Iso.refl _
  let j : basisDirectImage f ⋙ e.functor ≅ etaleDirectImage f :=
    Functor.isoWhiskerRight i.symm e.functor ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e.counitIso ≪≫ Functor.rightUnitor _
  let v := ((e.symm.toAdjunction.comp a).ofNatIsoRight j).leftAdjointUniq (inverseAdjunction f)
  exact preservesFiniteLimits_of_natIso v

/-- Inverse image preserves constant abelian sheaves, since direct image preserves global sections. -/
def inverseImageConstant : constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⋙ etaleInverseImage f ≅ constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} := by
  let T : Y.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y) (inferInstance : Etale (𝟙 Y))
  let hT : IsTerminal T := MorphismProperty.Over.mkIdTerminal @Etale Y
  let hXT := hT.isTerminalObj (etaleBaseChange f) T
  exact ((constantSheafAdj Y.smallEtaleTopology _ hT).comp (inverseAdjunction f)).leftAdjointUniq (constantSheafAdj X.smallEtaleTopology _ hXT)
/-- The coefficient map adjoint to pullback on units. -/
def inverseImageUnits : (etaleInverseImage f).obj (multiplicativeGroup Y) ⟶ multiplicativeGroup X :=
  ((inverseAdjunction f).homEquiv _ _).symm (unitsToDirectImage f)
section
private instance : (etaleInverseImage f).Additive := Functor.additive_of_preserves_binary_products _
private instance : (etaleInverseImage f).IsLeftAdjoint := (inverseAdjunction f).isLeftAdjoint
open Abelian in
/-- Pull back an extension and transport its two endpoints along the maps for
the constant integer sheaf and for the sheaf of units. -/
def cohomologicalPullback (n : ℕ) : Sheaf.H.{u} (multiplicativeGroup Y) n →+ Sheaf.H.{u} (multiplicativeGroup X) n :=
  ((Ext.mk₀ (inverseImageUnits f)).postcomp _ (Nat.add_zero n)).comp
    (((Ext.mk₀ ((inverseImageConstant f).inv.app (AddCommGrpCat.of (ULift.{u} ℤ)))).precomp _ (Nat.zero_add n)).comp
      ((etaleInverseImage f).mapExtAddHom _ _ n))
private def torsionMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (g : A →+ B) :
    AddCommGroup.torsion A →+ AddCommGroup.torsion B :=
  (g.comp (AddCommGroup.torsion A).subtype).codRestrict _ fun x => by
    change IsOfFinAddOrder (g x.val)
    have hx : IsOfFinAddOrder x.val := x.property
    obtain ⟨m, hm, hx'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, by rw [← map_nsmul, hx', map_zero]⟩
/-- Pullback on the torsion subgroup of the second étale cohomology of units. -/
def brauerPullback : Brauer Y →+ Brauer X := torsionMap (cohomologicalPullback f 2)
end

/-- The constant cohomological Brauer subgroup of a scheme over an affine base. -/
def constantBrauerSubgroup (R : CommRingCat.{u}) (p : X ⟶ Spec R) : AddSubgroup (Brauer X) :=
  (brauerPullback p).range

end
end ConjectureEGeometry.EtaleBrauer
