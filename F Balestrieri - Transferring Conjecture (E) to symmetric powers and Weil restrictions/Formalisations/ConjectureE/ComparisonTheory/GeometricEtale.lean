import ConjectureE.ComparisonTheory.GenericEtale

/-! # Spreading étaleness from a geometric fibre over a generic point -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Spread
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {Ω : Type} [Field Ω] {X Y S T V W : Scheme.{0}}
    {A B D R E : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing R] [CommRing E]

open SpreadCover CurveMap

theorem etale_range [IsAffine X] [IsAffine Y] [IsAffine V] [IsLocallyNoetherian Y]
    {f : X ⟶ Y} {i : T ⟶ X} {j : V ⟶ Y} {g : T ⟶ V}
    [LocallyOfFiniteType f] [Etale g] (sq : IsPullback i g f j)
    (loc : Localized j.appTop) : Set.range i ⊆ locus f := by
  haveI : IsAffine T := .of_isPullback sq
  haveI : IsNoetherianRing Γ(Y,⊤) := IsLocallyNoetherian.component_noetherian
    (X := Y) ⟨⊤,isAffineOpen_top _⟩
  have he : g.appTop.hom.Etale := by
    simpa [Scheme.Hom.appLE] using Etale.etale_appLE g (isAffineOpen_top _) (isAffineOpen_top _) le_rfl
  have ht : f.appTop.hom.FiniteType := by
    simpa [Scheme.Hom.appLE] using f.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) le_rfl
  rintro _ ⟨t,rfl⟩
  obtain ⟨z,rfl⟩ := T.isoSpec.inv.surjective t
  rw [← Scheme.Hom.comp_apply,← Scheme.isoSpec_inv_naturality,Scheme.Hom.comp_apply]
  apply locus_comp (a := Spec.map f.appTop) _ Y.isoSpec.inv
  · exact (Scheme.isoSpec_inv_naturality f).symm
  exact in_locus f.appTop ht _ (etale_localized (isPushout_appTop_of_isPullback sq) loc he z)

/-- If the indicated geometric fibre is étale, every point above the
generic point belongs to the étale locus. -/
theorem geometric_etale [IsAffine X] [IsAffine Y] [IsAffine S] [IsIntegral S]
    [IsLocallyNoetherian Y] {f : X ⟶ Y} {p : Y ⟶ S} {η : space Ω ⟶ S} [IsDominant η]
    {i : T ⟶ X} {g : T ⟶ V} {j : V ⟶ Y} {q : V ⟶ space Ω}
    [LocallyOfFiniteType f] [Etale g] (sq : IsPullback i g f j)
    (base : IsPullback j q p η) : Set.range i ⊆ locus f := by
  obtain ⟨K,hK,a,v,ev,l⟩ := generic_factor η
  haveI : Surjective v := ⟨fun _ => ⟨IsLocalRing.closedPoint _,Subsingleton.elim _ _⟩⟩
  haveI : Flat v := by
    letI := (Spec.preimage v).hom.toAlgebra
    rw [← Spec.map_preimage v]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr
      (inferInstance : Module.Flat K Ω))
  let a₀ := pullback.fst p a
  let b₀ := pullback.snd p a
  let m := pullback.lift j (q ≫ v) (show j ≫ p = (q ≫ v) ≫ a by rw [Category.assoc,ev,base.w])
  have em : m ≫ a₀ = j := pullback.lift_fst ..
  have hm : IsPullback m q b₀ v := by
    apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback p a)
    rw [em,ev]
    exact base
  let x := pullback.fst f a₀
  let y := pullback.snd f a₀
  let t := pullback.lift i (g ≫ m) (show i ≫ f = (g ≫ m) ≫ a₀ by rw [Category.assoc,em,sq.w])
  have et : t ≫ x = i := pullback.lift_fst ..
  have ht : IsPullback t g y m := by
    apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback f a₀)
    rw [et,em]
    exact sq
  haveI : Etale y := MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ht.flip
      (MorphismProperty.of_isPullback (P := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hm.flip
        ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩) inferInstance
  have hl := l.pushout (isPushout_appTop_of_isPullback (IsPullback.of_hasPullback p a))
  have hr := etale_range (IsPullback.of_hasPullback f a₀) hl
  rintro _ ⟨z,rfl⟩
  exact hr ⟨t z,by rw [← Scheme.Hom.comp_apply,et]⟩

end
end ConjectureE.SheafLift.Spread
