import ConjectureE.SheafLift.KummerCoproduct
import ConjectureE.SheafLift.KummerDegree

/-! # Trace over products commutes with finite decompositions -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive direct_exact

variable {ι : Type} [Fintype ι] {D : ι → Scheme.{0}} (q : Y ⟶ X) (a : S ⟶ X)
    (u : ∀ l, D l ⟶ S) (d : ∀ l, D l ⟶ X) (e : ∀ l, u l ≫ a = d l)

def basePiece (l : ι) : pullback q (d l) ⟶ pullback q a :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ u l)
    (by rw [Category.assoc,e,pullback.condition])

omit [Fintype ι] in
theorem basePiece_fst (l : ι) :
    basePiece q a u d e l ≫ pullback.fst q a = pullback.fst q (d l) :=
  pullback.lift_fst ..

omit [Fintype ι] in
theorem basePiece_snd (l : ι) :
    basePiece q a u d e l ≫ pullback.snd q a = pullback.snd q (d l) ≫ u l :=
  pullback.lift_snd ..

def baseColimit (hc : IsColimit (Cofan.mk S u)) :
    IsColimit (Cofan.mk (pullback q a) (basePiece q a u d e)) := by
  let h := (FinitaryExtensive.isVanKampen_finiteCoproducts hc).isUniversal
  exact (h.nonempty_isColimit_of_isPullback_left d a q
    (fun l => pullback.fst q (d l)) (fun l => pullback.snd q (d l))
    (fun l => IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
    (Cofan.mk _ (basePiece q a u d e)) (Iso.refl _) e
    (by intro l; simpa only [Iso.refl_hom, Category.id_comp] using basePiece_fst q a u d e l)
    (by intro l; simpa only [Iso.refl_hom, Category.id_comp] using basePiece_snd q a u d e l)).some

theorem base_sum [IsFinite a] [Flat a] [LocallyOfFinitePresentation a]
    [∀ l, IsFinite (d l)] [∀ l, Flat (d l)] [∀ l, LocallyOfFinitePresentation (d l)]
    (hc : IsColimit (Cofan.mk S u)) (b : H (pullback q a) n r) :
    tr (pullback.fst q a) n r b =
      ∑ l, tr (pullback.fst q (d l)) n r (rootsPullback (basePiece q a u d e l) n r b) := by
  haveI : ∀ l, IsFinite (basePiece q a u d e l ≫ pullback.fst q a) := by
    intro l; rw [basePiece_fst]; infer_instance
  haveI : ∀ l, Flat (basePiece q a u d e l ≫ pullback.fst q a) := by
    intro l; rw [basePiece_fst]; infer_instance
  haveI : ∀ l, LocallyOfFinitePresentation (basePiece q a u d e l ≫ pullback.fst q a) := by
    intro l; rw [basePiece_fst]; infer_instance
  rw [coproduct _ _ (baseColimit q a u d e hc)]
  exact Finset.sum_congr rfl fun l _ =>
    DFunLike.congr_fun (congr _ _ _ (basePiece_fst q a u d e l)) _

end
end ConjectureE.SheafLift.RootTrace
