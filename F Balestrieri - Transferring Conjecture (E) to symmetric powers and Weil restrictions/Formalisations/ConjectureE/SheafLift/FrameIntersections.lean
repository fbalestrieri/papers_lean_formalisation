import ConjectureE.Divisor.FlatStalks

/-! # Intersections of open tests at a chosen point -/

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

open UnitChart Divisor ChowFiniteOrder

abbrev Meet (U V : X.Etale) := pullback (toTop U) (toTop V)

abbrev fst (U V : X.Etale) : Meet U V ⟶ U := pullback.fst (toTop U) (toTop V)
abbrev snd (U V : X.Etale) : Meet U V ⟶ V := pullback.snd (toTop U) (toTop V)

theorem meet_square (U V : X.Etale) :
    IsPullback (fst U V).left (snd U V).left U.hom V.hom :=
  left_square (toTop U) (toTop V)

instance open_meet (U V : X.Etale) [IsOpenImmersion U.hom] [IsOpenImmersion V.hom] :
    IsOpenImmersion (Meet U V).hom := by
  haveI : IsOpenImmersion (fst U V).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (meet_square U V).flip inferInstance
  rw [← MorphismProperty.Over.w (fst U V)]
  infer_instance

abbrev Through (p : S ⟶ X) (U : X.Etale) := Set.range p ⊆ Set.range U.hom

theorem through_of_lift {p : S ⟶ X} {i : S ⟶ U.left} (e : i ≫ U.hom = p) :
    Through p U := fun _ ⟨s,h⟩ => ⟨i s,(congrArg (fun u : S ⟶ X => u s) e).trans h⟩

theorem through_left (p : S ⟶ X) (U : X.Etale) [IsOpenImmersion U.hom]
    (h : Through p U) : ∃ i : S ⟶ U.left, i ≫ U.hom = p :=
  ⟨_,IsOpenImmersion.lift_fac U.hom p h⟩

theorem through_meet {p : S ⟶ X} (hu : Through p U) (hv : Through p V) :
    Through p (Meet U V) := by
  intro t ht
  obtain ⟨u,eu⟩ := hu ht
  obtain ⟨v,ev⟩ := hv ht
  obtain ⟨w,ew,_⟩ := Scheme.exists_preimage_of_isPullback (meet_square U V) u v (eu.trans ev.symm)
  exact ⟨w,by rw [← MorphismProperty.Over.w (fst U V),Scheme.Hom.comp_apply]; exact (congrArg U.hom ew).trans eu⟩

theorem frame_mono (a b : U ⟶ V) [IsOpenImmersion V.hom] : a = b := by
  apply MorphismProperty.Over.Hom.ext
  exact (cancel_mono V.hom).mp ((MorphismProperty.Over.w a).trans
    (MorphismProperty.Over.w b).symm)

theorem to_meet (a : W ⟶ U) (b : W ⟶ V) : Nonempty (W ⟶ Meet U V) :=
  ⟨pullback.lift a b (by
    apply MorphismProperty.Over.Hom.ext
    exact (MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm)⟩

theorem through_point {R : CommRingCat.{0}} [IsLocalRing R] {p : Spec R ⟶ X}
    [IsOpenImmersion U.hom] (h : p (IsLocalRing.closedPoint _) ∈ Set.range U.hom) :
    Through p U := by
  rintro _ ⟨t,rfl⟩
  exact ((IsLocalRing.specializes_closedPoint t).map p.continuous).mem_open
    U.hom.isOpenEmbedding.isOpen_range h

theorem through_generic [IsIntegral X] [IsOpenImmersion U.hom] [Nonempty U.left] :
    Through (genericMorphism X) U := by
  apply through_point
  rw [genericMorphism,Scheme.fromSpecStalk_closedPoint]
  obtain ⟨x⟩ := ‹Nonempty U.left›
  exact ((genericPoint_spec X).specializes (Set.mem_univ (U.hom x))).mem_open
    U.hom.isOpenEmbedding.isOpen_range (Set.mem_range_self x)

end
end ConjectureE.SheafLift.Pic
