import Transfer.SymmetricComparison
import Transfer.SymmetricRestriction

/-! # Naturality for the identification by a common open -/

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
variable (C : Bridge p q) (K : Type) [Field K] [NumberField K]
  [Algebra k K] [Algebra L K] [IsScalarTower k L K]

omit [NumberField k] [NumberField L] [NumberField K] in
theorem natural_left :
    project L K (C.left ≫ p) ≫ (C.change L).left =
      (C.change K).left ≫ project L K p :=
  project_naturality L K C.left rfl

omit [NumberField k] [NumberField L] [NumberField K] in
theorem natural_right :
    project L K (C.left ≫ p) ≫ (C.change L).right =
      (C.change K).right ≫ project L K q :=
  project_naturality L K C.right C.comm

omit [NumberField k] in
/-- The arithmetic comparison fixed by a common open commutes with
restriction along successive extensions of number fields. -/
theorem compare_project (hp : Variety p) (hq : Variety q)
    (hL : FirstZeros (structureMap L p)) (hK : FirstZeros (structureMap K p))
    (b : Br (extended L p)) :
    brauerPullback (project L K q) ((C.change L).compare
      (ProjectiveSpace.variety_extension p hp (toBase k L))
      (ProjectiveSpace.variety_extension q hq (toBase k L)) hL b) =
      (C.change K).compare (ProjectiveSpace.variety_extension p hp (toBase k K))
        (ProjectiveSpace.variety_extension q hq (toBase k K)) hK
        (brauerPullback (project L K p) b) := by
  have hv := ProjectiveSpace.variety_extension q hq (toBase k K)
  haveI := hv.smooth
  haveI := hv.integral _
  apply open_brauer_injective (structureMap K q) (C.change K).right
  rw [restrict_compare, ← AddMonoidHom.comp_apply, ← brauerPullback_comp,
    ← C.natural_right K, brauerPullback_comp, AddMonoidHom.comp_apply]
  refine Eq.trans (congrArg (brauerPullback (project L K (C.left ≫ p)))
    ((C.change L).restrict_compare (ProjectiveSpace.variety_extension p hp (toBase k L))
      (ProjectiveSpace.variety_extension q hq (toBase k L)) hL b)) ?_
  have h := congrArg brauerPullback (C.natural_left (L := L) K)
  rw [brauerPullback_comp, brauerPullback_comp] at h
  exact DFunLike.congr_fun h b

end Bridge

end
end ConjectureE.Transfer.Symmetric
