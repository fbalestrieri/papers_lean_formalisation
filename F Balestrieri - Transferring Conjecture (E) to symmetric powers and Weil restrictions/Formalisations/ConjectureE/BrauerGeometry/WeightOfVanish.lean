import ConjectureE.BrauerGeometry.WeightFrames

/-! # Weight one from vanishing of the Brauer pullback -/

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

variable (b : integers Y ⟶ one (G Y)) (hb : b ≫ last (G Y) = record f z)
namespace Exact

theorem factor_id (s : Frame b C) : factor b s s (Map.ident C) = 1 := by
  apply (show Function.Injective (Additive.ofMul : C.U.Rˣ → Additive C.U.Rˣ) from fun _ _ e => e)
  apply (units C.U).injective
  apply atTest_injective (Injective.ι _) _
  change _ = atTest (Injective.ι (G Y)) _ (units C.U 0)
  rw [factor_spec,map_zero,map_zero]
  change res _ C.U.ident.site _ + C.chain.zero 0 - _ = _
  rw [Probe.site_ident,res_id,map_zero,add_zero,sub_self]

theorem factor_comp (s : Frame b C) (t : Frame b D) (u : Frame b E) (g : Map C D) (h : Map D E) :
    factor b s u (g.comp h) =
      Units.map h.base.hom.toMonoidHom (factor b s t g) * factor b t u h := by
  apply (show Function.Injective (Additive.ofMul : E.U.Rˣ → Additive E.U.Rˣ) from fun _ _ e => e)
  apply (units E.U).injective
  apply atTest_injective (Injective.ι _) _
  change _ = atTest (Injective.ι (G Y)) _ (units E.U
    (Additive.ofMul (Units.map h.base.hom.toMonoidHom (factor b s t g)) +
      Additive.ofMul (factor b t u h)))
  rw [map_add,map_add,factor_spec,units_res,natural,factor_spec,factor_spec,
    Map.lift_comp,map_sub,map_add,res_comp]
  simp only [Map.comp,Probe.Map.site_comp]
  abel

theorem factor_adjust (s : Frame b C) (t : Frame b D) (g : Map C D) (u : Sec (μ X n) D.a.P.test) :
    factor b s t (g.adjust u) =
      factor b s t g * Units.map D.r.toMonoidHom (D.a.P.scalar u) := by
  apply (show Function.Injective (Additive.ofMul : D.U.Rˣ → Additive D.U.Rˣ) from fun _ _ e => e)
  apply (units D.U).injective
  apply atTest_injective (Injective.ι _) _
  change _ = atTest (Injective.ι (G Y)) _ (units D.U
    (Additive.ofMul (factor b s t g) + Additive.ofMul (Units.map D.r.toMonoidHom (D.a.P.scalar u))))
  rw [map_add,map_add,factor_spec,factor_spec,Map.lift_adjust]
  simp only [Map.adjust]
  abel

def trivialization (hb : b ≫ last (G Y) = record f z) : Trivialization f z where
  Tag := Frame b
  cover := cover b hb
  unit := factor b
  id := factor_id b
  comp := factor_comp b
  adjust := factor_adjust b

end Exact

theorem of_vanish (f : Y ⟶ X) (z : Representative X n) (hn : 0 < n)
    (h : brauerPullback f (kummerBrauer X n hn (classOf.{0} z)) = 0) :
    Nonempty (Trivialization f z) := by
  have he := (class_record f z hn).symm.trans (congrArg Subtype.val h)
  obtain ⟨b,hb⟩ := class_zero (record f z) he
  exact ⟨Exact.trivialization b hb⟩

end
end ConjectureE.Gabber.Twist.Weight
