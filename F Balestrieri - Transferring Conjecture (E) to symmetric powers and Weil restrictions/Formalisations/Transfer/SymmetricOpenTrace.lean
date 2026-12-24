import Transfer.SymmetricBridge
import Transfer.SymmetricRestriction

/-! # The trace on the configuration open
The diagram is the finite étale marked covering ξ together with the
projection to the marked point. Base change is along the original k-scheme. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry.WeilEvaluation
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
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

variable {U : Scheme.{0}} (j : U ⟶ (globalConfiguration p (i := i) (Fin m)).toScheme) [IsOpenImmersion j]
  [Nonempty U] (a : U ⟶ Y) [IsOpenImmersion a]
  (ha : a ≫ q = j ≫ configurationStructure p (i := i) (Fin m))
local notation "q₁" => structureMap L q

local notation "c₀" => configurationStructure p (i := i) (Fin m)
local notation "ξ" => markedConfigurationMap p (i := i) l

/-- The finite étale correspondence defining ξ_* pr₁^* in the paper. -/
def configurationDiagram (p : X ⟶ space k) [IsProper p]
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    (l : Fin m) : FlatDiagram (configurationStructure p (i := i) (Fin m)) p := by
  letI : IsFinite (markedConfigurationMap p (i := i) l) := (globalConfiguration_finite_etale p l).1
  letI : Etale (markedConfigurationMap p (i := i) l) := (globalConfiguration_finite_etale p l).2
  exact { source := _
          left := markedConfigurationMap p (i := i) l
          right := configurationEvaluation p (i := i) l
          «over» := configurationEvaluation_over p l }

omit [NumberField k] [NumberField L] in
theorem trace_configuration_over (b : Br (extended L p)) :
    brauerPullback (extendMap L (c₀) M.s M.o M.ho) ((M.diagram.extend L).trace b) =
      ((configurationDiagram p (i := i) l).extend L).trace b := by
  let g := graphInChart p l M.s M.o M.ho
  let c := (g ≫ productMap M.s p M.o).toImage
  have hc : c ≫ M.diagram.right = configurationEvaluation p (i := i) l := by
    change _ ≫ (g ≫ productMap M.s p M.o).imageι ≫ pullback.snd M.s p = _
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc, productMap_snd,
      graphInChart_evaluation]
  exact trace_open M.diagram (configurationDiagram p (i := i) l) M.o M.ho c M.square hc b

omit [NumberField k] [NumberField L] [IsProper p] [IsProper q] in
theorem extend_comp {V : Scheme.{0}} {r : V ⟶ space k} (f : V ⟶ X) (hf : f ≫ p = r)
    (g : X ⟶ Y) (hg : g ≫ q = p) :
    extendMap L r q (f ≫ g) (by rw [Category.assoc, hg, hf]) =
      extendMap L r p f hf ≫ extendMap L p q g hg := by
  apply pullback.hom_ext
  · change _ ≫ ZeroCycle.projection L q = _ ≫ ZeroCycle.projection L q
    rw [extendMap_fst, Category.assoc, extendMap_fst, ← Category.assoc (extendMap ..),
      extendMap_fst, Category.assoc]
  · change _ ≫ structureMap L q = _ ≫ structureMap L q
    rw [extendMap_snd, Category.assoc, extendMap_snd, extendMap_snd]

omit [NumberField k] [NumberField L] [IsProper q] in
theorem trace_on_common (b : Br (extended L p)) :
    brauerPullback ((via M j a ha).change L).left ((M.diagram.extend L).trace b) =
      brauerPullback (extendMap L ((j ≫ M.o) ≫ M.s) (c₀) j
        (by rw [Category.assoc, M.ho])) (((configurationDiagram p (i := i) l).extend L).trace b) := by
  change brauerPullback (extendMap L ((j ≫ M.o) ≫ M.s) M.s (j ≫ M.o) rfl) _ = _
  rw [extend_comp j (show j ≫ (c₀) = (j ≫ M.o) ≫ M.s by rw [Category.assoc, M.ho])
    M.o M.ho, brauerPullback_comp, AddMonoidHom.comp_apply, trace_configuration_over]

end Symmetric
end
end ConjectureE.Transfer
