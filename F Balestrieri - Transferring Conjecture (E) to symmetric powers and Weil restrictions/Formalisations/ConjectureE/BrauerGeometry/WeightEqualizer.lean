import ConjectureE.BrauerGeometry.WeightPair

/-! # Independence of the arrow over a fixed map of source probes -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight
open SheafLift SheafLift.RootTrace Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n : ℕ}
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

variable {C D E F : Chart f z} {T V W : Y.Etale}
namespace Refine

/-- Two lifts through an étale map agree on an open neighbourhood of
the image of any test on which they agree. -/
theorem equalize {W : Scheme.{0}} (p : X ⟶ Z) [Etale p]
    (i j : Y ⟶ X) (e : i ≫ p = j ≫ p) (m : W ⟶ Y)
    (h : m ≫ i = m ≫ j) (x : W) :
    ∃ (R : CommRingCat.{0}) (s : Spec R ⟶ Y) (_ : Etale s),
      s ≫ i = s ≫ j ∧ m x ∈ Set.range s := by
  let g := pullback.lift i j e
  let d := pullback.diagonal p
  let a := pullback.fst g d
  let b := pullback.snd g d
  have E : m ≫ g = (m ≫ i) ≫ d := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc,g,d,pullback.lift_fst,pullback.lift_snd,
        pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id,h]
  let r := pullback.lift m (m ≫ i) E
  obtain ⟨R,t,ht,w,hw⟩ := Scheme.exists_Spec_apply_eq (r x)
  have he : a ≫ g = b ≫ d := pullback.condition
  have ha : a ≫ i = a ≫ j := by
    have hu := congrArg (· ≫ pullback.fst p p) he
    have hv := congrArg (· ≫ pullback.snd p p) he
    simp only [Category.assoc,g,d,pullback.lift_fst,pullback.lift_snd,
      pullback.diagonal_fst,pullback.diagonal_snd] at hu hv
    exact hu.trans hv.symm
  haveI : Etale d := inferInstanceAs (Etale (pullback.diagonal p))
  haveI : Etale a := inferInstanceAs (Etale (pullback.fst g d))
  refine ⟨R,t ≫ a,inferInstance,by rw [Category.assoc,Category.assoc,ha],w,?_⟩
  rw [Scheme.Hom.comp_apply,hw,← Scheme.Hom.comp_apply,pullback.lift_fst]

end Refine

end
end ConjectureE.Gabber.Twist.Weight
