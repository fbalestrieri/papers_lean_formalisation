import Transfer.WeilBaseProduct
import Transfer.WeilProductInjection
import Transfer.WeilTraceInjection

/-! # The sum of the factor Brauer maps in equation (6.1)

For any decomposition of L ⊗ K, the map is the sum of pullbacks of
the Weil traces of the individual evaluation maps. The vanishing of the
first geometric Kummer groups suffices for bijectivity.
-/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ProjectiveWeil
namespace ConjectureE.Transfer.Weil
open SheafLift Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K L : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] [Field L] [NumberField L] [Algebra k L]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ space K)
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "W" => structureMap b p (i := j)

namespace TensorFactors

variable {I : Type} [Fintype I] {F : I → Type} [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] [∀ i, Algebra L (F i)] [∀ i, Algebra K (F i)]
  [∀ i, Module.Finite L (F i)] (A : TensorFactors k K L F)
  {υ τ : I → Type} [∀ i, Fintype (υ i)] [∀ i, DecidableEq (υ i)]
  (c : ∀ i, Module.Basis (υ i) L (F i))
  (u : ∀ i, ZeroCycle.extended (F i) p ⟶ Proj (MvPolynomial.homogeneousSubmodule (τ i) (F i)))
  [∀ i, IsClosedImmersion (u i)]

local notation "P" => fun i : I => ZeroCycle.structureMap (F i) p
local notation "V" => factorMap p c u

/-- The factor maps on Brauer classes modulo constants. -/
def traces : (∀ i, ModuloConstants ((P) i)) →+ (∀ i, ModuloConstants (V i)) :=
  Pi.addMonoidHom fun i =>
    (ConjectureE.Weil.traceModulo (V i) ((P) i)
      (ProjectiveWeil.evaluation (c i) ((P) i) (i := u i)) (evaluation_over (c i) ((P) i))).comp
        (Pi.evalAddMonoidHom _ i)

/-- The map of equation (6.1). -/
def traceSum : (∀ i, ModuloConstants ((P) i)) →+
    ModuloConstants (ZeroCycle.structureMap L W) :=
  (A.schemeProduct b p j c u).brauerSum.comp (traces p c u)

theorem traceSum_bijective (hp : Variety p)
    (hz : ∀ i, ∀ n : ℕ, 0 < n → FirstZero ((P) i) n) :
    Function.Bijective (A.traceSum b p j c u) := by
  have hv (i : I) : Variety ((P) i) :=
    ProjectiveSpace.variety_extension p hp (ZeroCycle.toBase K (F i))
  have hs : Function.Bijective (traces p c u) :=
    (Equiv.piCongrRight fun i => Equiv.ofBijective _
      (Kummer.single_bijective (c i) ((P) i) (u i) (hv i) (hz i))).bijective
  have hq : Variety (ZeroCycle.structureMap L W) :=
    ProjectiveSpace.variety_extension W (Kummer.variety b p j hp) (ZeroCycle.toBase k L)
  exact ((A.schemeProduct b p j c u).brauerSum_bijective
    (fun i => Kummer.variety (c i) _ (u i) (hv i)) hq
    (fun i n hn => (Kummer.decomposition (c i) _ (u i) (hv i) hn (hz i n hn)).1)).comp hs

end TensorFactors
end
end ConjectureE.Transfer.Weil
