import Transfer.SymmetricOpenTrace
import Transfer.SymmetricTrace
import Transfer.SymmetricSingle

/-! # The unramified trace on any smooth projective model
We choose a marked resolution to construct the map. Its restriction to
the prescribed open fixes it uniquely, independently of this choice. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry.WeilEvaluation
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 400000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra MarkedCycleFibre.algebra
  MarkedCycleFibre.finite MarkedCycleFibre.closed ZeroCycle.finite_over_base

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  {X Y : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k} [IsProper p] [IsProper q]
open ConjectureEGeometry.AuxiliaryIncidence ConjectureEGeometry.CorrespondenceCycles
open ConjectureEGeometry.FlatCurvePullback
namespace Symmetric

variable {σ : Type} {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
  [IsClosedImmersion i] {m : ℕ} {l : Fin m} (M : MarkedResolution p i l)

local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "p₁" => structureMap L p
local notation "s₁" => structureMap L M.s

local notation "c₀" => configurationStructure p (i := i) (Fin m)
local notation "q₁" => structureMap L q

variable (C : Bridge (configurationStructure p (i := i) (Fin m)) q)
    (hp : Variety p) (hq : Variety q)
    (ht : ∀ n : ℕ, 0 < n → ∀ x : Pic.H (geometricSpace p), n • x = 0 → x = 0)
    (L) [Module.Finite k L]

include C in
omit [NumberField k] [NumberField L] [IsProper p] [IsProper q] [Module.Finite k L] in
theorem config_nonempty : Nonempty (W).toScheme :=
  ⟨C.left (Classical.arbitrary C.obj)⟩

def resolution (l : Fin m) : MarkedResolution p i l :=
  (BrauerGeometry.Incidence.nonempty p i l hp (config_nonempty C) BrauerGeometry.Resolution.strong).some

def identification (hp : Variety p) (hq : Variety q)
    (ht : ∀ n : ℕ, 0 < n → ∀ x : Pic.H (geometricSpace p), n • x = 0 → x = 0) :
    Br (extended L M.s) ≃+ Br (extended L q) :=
  ((via M C.left C.right C.comm).change L).compare
    (ProjectiveSpace.variety_extension M.s M.variety (toBase k L))
    (ProjectiveSpace.variety_extension q hq (toBase k L))
    (first_extend (first_marked M hp (first_of_picard hp ht) (config_nonempty C)))

omit [NumberField k] [NumberField L] [IsProper p] [IsProper q] [Module.Finite k L] in
/-- Pullback equality along two maps after base change is unchanged
if the same structure morphism is written in a different way. -/
theorem change_structure {U : Scheme.{0}} {r s : U ⟶ space k} {f : U ⟶ X} {g : U ⟶ Y}
    {hf : f ≫ p = r} {hg : g ≫ q = r} {hf' : f ≫ p = s} {hg' : g ≫ q = s}
    {x : Br (extended L p)} {y : Br (extended L q)}
    (h : brauerPullback (extendMap L r p f hf) x = brauerPullback (extendMap L r q g hg) y) :
    brauerPullback (extendMap L s p f hf') x = brauerPullback (extendMap L s q g hg') y := by
  have he := hf.symm.trans hf'
  cases he
  exact h

omit [IsProper q] in
theorem identification_open (b : Br (extended L p)) :
    brauerPullback (C.change L).right (identification L M C hp hq ht ((M.diagram.extend L).trace b)) =
      brauerPullback (C.change L).left (((configurationDiagram p (i := i) l).extend L).trace b) := by
  have h := ((via M C.left C.right C.comm).change L).restrict_compare
    (ProjectiveSpace.variety_extension M.s M.variety (toBase k L))
    (ProjectiveSpace.variety_extension q hq (toBase k L))
    (first_extend (first_marked M hp (first_of_picard hp ht) (config_nonempty C)))
    ((M.diagram.extend L).trace b)
  exact change_structure L (f := C.right) (g := C.left) (hf' := C.comm) (hg' := rfl)
    (hf := (via M C.left C.right C.comm).comm)
    (hg := show C.left ≫ (c₀) = (C.left ≫ M.o) ≫ M.s by rw [Category.assoc, M.ho])
    (h.trans (trace_on_common M C.left C.right C.comm b))

/-- The arithmetic λ_unr,L. -/
def unramified (l : Fin m) : Br (extended L p) →+ Br (extended L q) :=
  let D := resolution C hp l
  (identification L D C hp hq ht).toAddMonoidHom.comp (D.diagram.extend L).trace

omit [IsProper q] in
theorem unramified_open (l : Fin m) (b : Br (extended L p)) :
    brauerPullback (C.change L).right (unramified L C hp hq ht l b) =
      brauerPullback (C.change L).left (((configurationDiagram p (i := i) l).extend L).trace b) :=
  identification_open L (resolution C hp l) C hp hq ht b

omit [IsProper q] in
theorem unramified_eq (b : Br (extended L p)) :
    unramified L C hp hq ht l b = identification L M C hp hq ht ((M.diagram.extend L).trace b) := by
  have hv := ProjectiveSpace.variety_extension q hq (toBase k L)
  haveI := hv.smooth
  haveI := hv.integral _
  apply open_brauer_injective (structureMap L q) (C.change L).right
  exact (unramified_open L C hp hq ht l b).trans (identification_open L M C hp hq ht b).symm

end Symmetric
end
end ConjectureE.Transfer
