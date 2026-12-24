import ConjectureE.ComparisonTheory.RelativeModel

/-! # Changing the base of a pointed model -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Spread
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {Ω : Type} [Field Ω] {X Y S T V W : Scheme.{0}}
    {P Q L M : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω} {i : Y ⟶ X}
    {η : space Ω ⟶ S}

variable (h : IsPullback i q p η) (F : Stage η)

def liftPoint (h : IsPullback i q p η) (F : Stage η) : Y ⟶ pullback p F.down :=
  pullback.lift i (q ≫ F.pt) (by rw [Category.assoc,F.eq,h.w])

@[reassoc]
theorem liftPoint_fst : liftPoint h F ≫ pullback.fst p F.down = i :=
  pullback.lift_fst ..

@[reassoc]
theorem liftPoint_snd : liftPoint h F ≫ pullback.snd p F.down = q ≫ F.pt :=
  pullback.lift_snd ..

theorem liftPoint_cart :
    IsPullback (liftPoint h F) q (pullback.snd p F.down) F.pt := by
  apply IsPullback.of_right _ (liftPoint_snd ..) (IsPullback.of_hasPullback p F.down)
  rw [liftPoint_fst,F.eq]
  exact h

theorem point_factor {g : T ⟶ Y} {a : V ⟶ F.base} {b : V ⟶ X} {v : T ⟶ V}
    (square : IsPullback v (g ≫ q) a F.pt)
    (w : v ≫ b = g ≫ i) (e : b ≫ p = a ≫ F.down) :
    IsPullback v g (pullback.lift b a e) (liftPoint h F) := by
  apply IsPullback.of_bot _ _ (liftPoint_cart h F)
  · rw [pullback.lift_snd]
    exact square
  · apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,Category.assoc,liftPoint_fst,w]
    · rw [Category.assoc,pullback.lift_snd,Category.assoc,liftPoint_snd,square.w,Category.assoc]

theorem affine_model [IsAffine X] [IsAffine S] [LocallyOfFiniteType p] [IsAffine T]
    (h : IsPullback i q p η) (g : T ⟶ Y) [LocallyOfFiniteType g] :
    ∃ (F : Stage η) (Z : Scheme.{0}) (_ : IsAffine Z) (j : T ⟶ Z)
      (r : Z ⟶ pullback p F.down), LocallyOfFiniteType r ∧ IsPullback j g r (liftPoint h F) := by
  haveI : LocallyOfFiniteType q := MorphismProperty.of_isPullback h inferInstance
  obtain ⟨F,Z,hZ,j,b,a,hb,hs,hj,he⟩ :=
    relative_affine η p (g ≫ q) (g ≫ i) (by rw [Category.assoc,h.w,Category.assoc])
  haveI : LocallyOfFiniteType (pullback.lift a b he ≫ pullback.snd p F.down) := by
    rw [pullback.lift_snd]; infer_instance
  exact ⟨F,Z,hZ,j,_,locallyOfFiniteType_of_comp _ (pullback.snd p F.down),
    point_factor h F hs hj he⟩

variable (G : Stage F.pt)

def transition (p : X ⟶ S) (F : Stage η) (G : Stage F.pt) :
    pullback p (F.comp G).down ⟶ pullback p F.down :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ G.down)
    (by rw [pullback.condition,Category.assoc]; rfl)

@[reassoc]
theorem transition_fst : transition p F G ≫ pullback.fst p F.down =
    pullback.fst p (F.comp G).down := pullback.lift_fst ..

@[reassoc]
theorem transition_snd : transition p F G ≫ pullback.snd p F.down =
    pullback.snd p (F.comp G).down ≫ G.down := pullback.lift_snd ..

theorem transition_cart : IsPullback (transition p F G) (pullback.snd p (F.comp G).down)
    (pullback.snd p F.down) G.down := by
  apply IsPullback.of_right _ (transition_snd ..) (IsPullback.of_hasPullback p F.down)
  rw [transition_fst]
  exact IsPullback.of_hasPullback p (F.comp G).down

@[reassoc]
theorem liftPoint_transition : liftPoint h (F.comp G) ≫ transition p F G = liftPoint h F := by
  apply pullback.hom_ext
  · rw [Category.assoc,transition_fst,liftPoint_fst,liftPoint_fst]
  · rw [Category.assoc,transition_snd,← Category.assoc,liftPoint_snd,liftPoint_snd]
    change (q ≫ G.pt) ≫ G.down = _
    rw [Category.assoc,G.eq]

end
end ConjectureE.SheafLift.Spread
