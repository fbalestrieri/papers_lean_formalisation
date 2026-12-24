import ConjectureE.BrauerGeometry.ImageCriterion
import ConjectureE.BrauerGeometry.ProductMarkings
import ConjectureE.SymmetricModels.Configuration

/-! # The incidence μₙ trace for a marked resolution after arbitrary scalar extension -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.GeometricModels.MarkedResolution
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Infinitesimal SheafLift SheafLift.RootTrace
variable {k L : Type} [Field k] [Field L] {X V U T Y Z S : Scheme.{0}} {n m : ℕ}

open Adelic ZeroCycle Symmetric Symmetric.Atlas ProjectiveQuotient AuxiliaryIncidence
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type} [CharZero k] {p : X ⟶ space k} [IsProper p]
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    {l : Fin m} (M : MarkedResolution p i l) (hp : Variety p)
    (hw : Nonempty (globalConfiguration p (i := i) (Fin m)).toScheme)
local notation "F" => graphInChart p l M.s M.o M.ho
local notation "D" => system p M hp hw

def markings : (D).Markings M.diagram M.o := by
  let c := (F ≫ productMap M.s p M.o).toImage
  have hc : c ≫ M.diagram.right = configurationEvaluation p (i := i) l := by
    change _ ≫ (F ≫ productMap M.s p M.o).imageι ≫ pullback.snd M.s p = _
    rw [← Category.assoc,Scheme.Hom.toImage_imageι,Category.assoc,productMap_snd,
      graphInChart_evaluation]
  let a := mark p (i := i) l ≫ c
  have ha : a ≫ M.diagram.left = (D).q ≫ M.o := by
    rw [show a = _ from rfl,Category.assoc,M.square.w,← Category.assoc,mark_over]
    rfl
  have he : a ≫ M.diagram.right = (D).j ≫ (D).π l := by
    rw [show a = _ from rfl,Category.assoc,hc,configurationEvaluation,← Category.assoc,
      mark_ι,Category.assoc]
    rfl
  haveI := M.variety.smooth
  haveI : Smooth (configurationStructure p (i := i) (Fin m)) := by
    rw [← M.ho]
    infer_instance
  haveI : IsSeparated (configurationStructure p (i := i) (Fin m)) := by
    rw [← M.ho]
    infer_instance
  haveI : IsReduced (D).U := BrauerGeometry.Image.reduced_smooth
    ((D).q ≫ configurationStructure p (Fin m))
  refine {
    rank := fun x => M.rank x (M.o x)
    etale := ?_
    lift := fun t => (D).action (Equiv.swap l t) ≫ a
    left := ?_
    right := ?_ }
  · rw [← M.square.isoPullback_inv_snd]
    haveI : Etale (markedConfigurationMap p (i := i) l) :=
      (globalConfiguration_finite_etale p l).2
    infer_instance
  · intro t
    rw [Category.assoc,ha,← Category.assoc,Ordered.action_q]
  intro t
  rw [Category.assoc,he,Ordered.action_eval,Equiv.swap_apply_left]

include hp hw in
/-- The incidence trace on the Kummer classes over any field extension,
using the ordered configuration and open immersion after base change. -/
theorem transfer_over (L : Type) [Field L] [Algebra k L] :
    ∃ (V : Scheme.{0}) (s : V ⟶ space L)
      (T : Symmetric.Ordered (ZeroCycle.structureMap L p) s (Fin m))
      (o : V ⟶ extended L M.s),
      IsOpenImmersion o ∧ o ≫ ZeroCycle.structureMap L M.s = s ∧ Nonempty V ∧
        T.Transfer (M.diagram.extend L) o := by
  let s := configurationStructure p (i := i) (Fin m)
  haveI : Nonempty (Fin m) := ⟨l⟩
  let u := extendMap L s M.s M.o M.ho
  haveI : IsOpenImmersion u := MorphismProperty.of_isPullback
    (extendMap_square L s M.s M.o M.ho).flip M.openImmersion
  exact ⟨_,_,Symmetric.Ordered.change L (D),u,inferInstance,extendMap_snd L s M.s M.o M.ho,
    nonempty_extended s L,((M.markings hp hw).extend L M.ho).transfer⟩

end
end ConjectureE.GeometricModels.MarkedResolution
