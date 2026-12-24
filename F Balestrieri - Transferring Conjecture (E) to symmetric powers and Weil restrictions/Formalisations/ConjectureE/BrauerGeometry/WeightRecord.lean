import ConjectureE.BrauerGeometry.WeightCharts
import ConjectureE.SheafLift.LargerCoefficients

/-! # A representative for the Brauer pullback and the affine unit comparison -/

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
local notation "μ" => KummerSequence.rootsOfUnity
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

open Third
variable {C D E : Chart f z}

def record (f : Y ⟶ X) (z : Representative X n) : integers Y ⟶ two (G Y) :=
  pullGlobal f (rootsSecond n f) z ≫ nextMap (nextMap (kummerInclusion Y n))

theorem class_record (f : Y ⟶ X) (z : Representative X n) (hn : 0 < n) :
    (brauerPullback f (kummerBrauer X n hn (classOf.{0} z))).val =
      classOf.{0} (record f z) := by
  rw [kummerBrauer_natural,kummerBrauer_val,roots_class]
  let a := pullGlobal f (rootsSecond n f) z
  have H := class_map.{0} (𝟭 (Ab Y)) (kummerInclusion Y n) a
  rw [mapExt_id] at H
  exact H

theorem vanishing (f : Y ⟶ X) (z : Representative X n) (hn : 0 < n) :
    brauerPullback f (kummerBrauer X n hn (classOf.{0} z)) = 0 ↔
      Lifts (G Y) (value (record f z) (Brauer.topTest Y)) := by
  rw [← cohom_vanish,cohom_value,← class_record f z hn]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

def units (P : Probe Y) : Additive P.Rˣ ≃+ Sec (G Y) P.test :=
  (Units.mapEquiv (Scheme.ΓSpecIso (.of P.R)).symm.commRingCatIsoToRingEquiv.toMulEquiv).toAdditive.trans
    (sectionsUnits P.test)

theorem units_apply (P : Probe Y) (u : P.Rˣ) :
    units P (Additive.ofMul u) = unitSection Y P.test
      (Units.map (Scheme.ΓSpecIso (.of P.R)).inv.hom.toMonoidHom u) := rfl

theorem units_res {U V : Probe Y} (g : U.Map V) (u : U.Rˣ) :
    units V (Additive.ofMul (Units.map g.hom.toMonoidHom u)) =
      res (G Y) g.site (units U (Additive.ofMul u)) := by
  rw [units_apply,units_apply,← gamma_unit]
  exact (map_unitSection g.site _).symm

def Chart.chain (C : Chart f z) : ChainMap (μ X n) C.a.P.test (G Y) C.U.test :=
  (changeCoeff (kummerInclusion Y n) C.U.test).comp (rootsMap (V := C.U.test) (T := C.a.P.test) n f (spec C.r) C.comm)

theorem Chart.chain_coeff (C : Chart f z) (u : Sec (μ X n) C.a.P.test) :
    C.chain.coeff u = units C.U (Additive.ofMul (Units.map C.r.toMonoidHom (C.a.P.scalar u))) := by
  change atTest (kummerInclusion Y n) C.U.test ((rootsMap (V := C.U.test) (T := C.a.P.test) n f (spec C.r) C.comm).coeff u) = _
  rw [root_units,← rootUnit_spec,pull_units,units_apply,← gamma_unit,Probe.scalar_inv]
  rfl

end
end ConjectureE.Gabber.Twist.Weight
