import ConjectureE.BrauerGeometry.WeightRecord

/-! # Transport of primitive differences along arrows of the pullback -/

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
variable {C D E F : Chart f z}

theorem Map.square (g : Map C D) :
    D.chain.Square C.chain g.twist.base.site g.base.site := by
  have sq := rootsSquare n f (T := D.a.P.test) (U := C.a.P.test)
    (V := D.U.test) (W := C.U.test) (spec D.r) D.comm (spec C.r) C.comm
    g.twist.base.site g.base.site (by
      change spec D.r ≫ spec g.twist.hom = spec g.base.hom ≫ spec C.r
      rw [spec_comp,spec_comp,g.eqn])
  have t := change_square_same (kummerInclusion Y n) g.base.site
  constructor
  · intro x
    simp only [Chart.chain,ChainMap.comp,AddMonoidHom.comp_apply,sq.coeff,t.coeff]
  · intro x
    simp only [Chart.chain,ChainMap.comp,AddMonoidHom.comp_apply,sq.zero,t.zero]
  · intro x
    simp only [Chart.chain,ChainMap.comp,AddMonoidHom.comp_apply,sq.first,t.first]
  · intro x
    simp only [Chart.chain,ChainMap.comp,AddMonoidHom.comp_apply,sq.second,t.second]

def Chart.prim (C : Chart f z) : Sec (one (G Y)) C.U.test :=
  C.chain.first C.a.prim

def Map.lift (g : Map C D) : Sec (mid (G Y)) D.U.test :=
  D.chain.zero g.twist.lift

theorem Chart.last_prim (C : Chart f z) :
    atTest (last (G Y)) C.U.test C.prim = value (record f z) C.U.test := by
  rw [Chart.prim,← C.chain.last_comm,C.a.eqn]
  have e := pull_value f (rootsSecond n f) z (V := C.U.test) (U := C.a.P.test)
    (spec C.r) C.comm
  exact congrArg (atTest (nextMap (nextMap (kummerInclusion Y n))) C.U.test) e

theorem Map.step_lift (g : Map C D) :
    atTest (step (G Y)) D.U.test g.lift = res _ g.base.site C.prim - D.prim := by
  rw [Map.lift,← D.chain.step_comm,g.twist.eqn,map_sub,g.square.first]
  rfl

theorem Map.lift_comp (g : Map C D) (h : Map D E) :
    (g.comp h).lift = res _ h.base.site g.lift + h.lift := by
  change E.chain.zero (res _ h.twist.base.site g.twist.lift + h.twist.lift) = _
  rw [map_add,h.square.zero]
  rfl

theorem Map.lift_adjust (g : Map C D) (u : Sec (μ X n) D.a.P.test) :
    (g.adjust u).lift = g.lift + atTest (Injective.ι (G Y)) D.U.test
      (units D.U (Additive.ofMul (Units.map D.r.toMonoidHom (D.a.P.scalar u)))) := by
  change D.chain.zero (g.twist.lift + atTest (Injective.ι _) _ u) = _
  rw [map_add,D.chain.inc,D.chain_coeff]
  rfl

end
end ConjectureE.Gabber.Twist.Weight
