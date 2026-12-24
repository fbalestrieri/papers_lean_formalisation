import ConjectureE.BrauerGeometry.WeightTransport

/-! # Local frames for an exact Brauer representative -/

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
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

open Third
variable {C D E F : Chart f z}

variable (b : integers Y ⟶ one (G Y)) (hb : b ≫ last (G Y) = record f z)
namespace Exact

structure Frame (b : integers Y ⟶ one (G Y)) (C : Chart f z) : Type 1 where
  v : Sec (mid (G Y)) C.U.test
  eqn : atTest (step (G Y)) _ v = value b C.U.test - C.prim

theorem prim_res (C : Chart f z) {P : Probe Y} (g : C.U.Map P) :
    (C.restrict g).prim = res _ g.site C.prim := by
  have H := (Map.restrict C g).step_lift
  change atTest (step (G Y)) P.test ((C.restrict g).chain.zero 0) = _ at H
  rw [map_zero,map_zero] at H
  exact (sub_eq_zero.mp H.symm).symm

include hb in
theorem cover (C : Chart f z) (x : space C.U.R) :
    ∃ (D : Chart f z) (g : Map C D) (t : space D.U.R),
      spec g.base.hom t = x ∧ Nonempty (Frame b D) := by
  have h : atTest (last (G Y)) _ (value b C.U.test - C.prim) = 0 := by
    rw [map_sub,C.last_prim,← hb]
    exact sub_self _
  obtain ⟨S,_,_,_,_,v,hv⟩ := C.U.lift_step _ _ h
  have ff := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
    (RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat C.U.R S))).2
  obtain ⟨t,ht⟩ := ff x
  refine ⟨_,Map.restrict C (C.U.inc S),t,ht,⟨v,?_⟩⟩
  rw [map_sub,res_value] at hv
  rw [prim_res]
  exact hv

theorem difference (s : Frame b C) (t : Frame b D) (g : Map C D) :
    ∃ u : Sec (G Y) D.U.test, atTest (Injective.ι _) _ u =
      res _ g.base.site s.v + g.lift - t.v := by
  apply step_exact
  rw [map_sub,map_add,natural,s.eqn,t.eqn,g.step_lift,map_sub,res_value]
  abel

def factor (s : Frame b C) (t : Frame b D) (g : Map C D) : D.U.Rˣ :=
  Additive.toMul ((units D.U).symm (difference b s t g).choose)

theorem factor_spec (s : Frame b C) (t : Frame b D) (g : Map C D) :
    atTest (Injective.ι _) _ (units D.U (Additive.ofMul (factor b s t g))) =
      res _ g.base.site s.v + g.lift - t.v := by
  change atTest (Injective.ι (G Y)) _ (units D.U ((units D.U).symm _)) = _
  rw [AddEquiv.apply_symm_apply]
  exact (difference b s t g).choose_spec

end Exact

end
end ConjectureE.Gabber.Twist.Weight
