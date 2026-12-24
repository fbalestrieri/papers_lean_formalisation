import Transfer.SymmetricNaturality

/-! # Evaluation of the common-open comparison at extension-valued points -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry.WeilEvaluation
namespace ConjectureE.Transfer.Symmetric
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic SheafLift
open Infinitesimal BrauerGeometry.Trace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  {X Y S T : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k}

namespace Bridge
variable (C : Bridge p q) (K : Type) [Field K]
  [Algebra k K] [Algebra L K] [IsScalarTower k L K]

omit [NumberField k] in
theorem compare_point (hp : Variety p) (hq : Variety q)
    (van : FirstZeros (structureMap L p))
    (y : space K ⟶ C.obj) (hy : y ≫ C.left ≫ p = toBase k K) :
    ∃ w : space K ⟶ extended L p,
      w ≫ ZeroCycle.projection L p = y ≫ C.left ∧ w ≫ structureMap L p = toBase L K ∧
      ∀ b : Br (extended L p), brauerPullback
        (liftPoint q (y ≫ C.right) (by rw [Category.assoc, C.comm, hy]))
        (brauerPullback (project L K q)
          ((C.change L).compare (ProjectiveSpace.variety_extension p hp (toBase k L))
            (ProjectiveSpace.variety_extension q hq (toBase k L)) van b)) = brauerPullback w b := by
  let u : space K ⟶ (C.change L).obj :=
    pullback.lift y (toBase L K) (hy.trans (fieldExtensionMap_comp L K).symm)
  have hu : u ≫ ZeroCycle.projection L (C.left ≫ p) = y := pullback.lift_fst ..
  have hv : u ≫ structureMap L (C.left ≫ p) = toBase L K := pullback.lift_snd ..
  have hl : (C.change L).left ≫ structureMap L p = structureMap L (C.left ≫ p) :=
    extendMap_snd L _ p C.left rfl
  have hr : (C.change L).right ≫ structureMap L q = structureMap L (C.left ≫ p) :=
    extendMap_snd L _ q C.right C.comm
  let z := liftPoint q (y ≫ C.right) (by rw [Category.assoc, C.comm, hy])
  have hz : z ≫ project L K q = u ≫ (C.change L).right := by
    apply pullback.hom_ext
    · change _ ≫ ZeroCycle.projection L q = _ ≫ ZeroCycle.projection L q
      rw [Category.assoc, project_fst, Category.assoc, change_right, ← Category.assoc, hu]
      exact pullback.lift_fst ..
    · change _ ≫ structureMap L q = _ ≫ structureMap L q
      rw [Category.assoc, project_snd, ← Category.assoc,
        show z ≫ structureMap K q = 𝟙 _ from pullback.lift_snd ..,
        Category.id_comp, Category.assoc, hr, hv]
  refine ⟨u ≫ (C.change L).left, ?_, ?_, ?_⟩
  · rw [Category.assoc, change_left, ← Category.assoc, hu]
  · rw [Category.assoc, hl, hv]
  intro b
  have e := (C.change L).restrict_compare
    (ProjectiveSpace.variety_extension p hp (toBase k L))
    (ProjectiveSpace.variety_extension q hq (toBase k L)) van b
  have H := congrArg brauerPullback hz
  rw [brauerPullback_comp, brauerPullback_comp] at H
  rw [brauerPullback_comp u _]
  exact (DFunLike.congr_fun H _).trans (congrArg (brauerPullback u) e)

end Bridge

end
end ConjectureE.Transfer.Symmetric
